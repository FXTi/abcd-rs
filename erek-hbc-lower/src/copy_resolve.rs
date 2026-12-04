//! Deterministic (`N20`) slot-level parallel-copy sequentialization (`O(N)` Kahn
//! topological peel + reserved `copy_temp` cycle breaker).

use std::collections::{HashMap, HashSet, VecDeque};

use erek_hbc_isa::{HbcOp, Reg};

/// Error returned when sequentializing a parallel copy set in register space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum CopyResolveError {
    /// A slot cycle required `copy_temp`, which was unavailable or collided with the cycle.
    #[error("parallel-copy cycle requires an uninvolved temporary register")]
    CycleNeedsTemp,
}

/// Sequentialize parallel `(src_reg, dst_reg)` copies in physical [`Reg`] space (`O(N)`),
/// breaking register-swap cycles via `copy_temp`.
pub fn resolve_reg_copies(
    copies: &[(Reg, Reg)],
    copy_temp: Option<Reg>,
) -> Result<Vec<(Reg, Reg)>, CopyResolveError> {
    if copies.is_empty() {
        return Ok(Vec::new());
    }

    // 1. Deduplicate non-identity `(src, dst)` pairs in deterministic input order (`N20`).
    let mut seen: HashSet<(Reg, Reg)> = HashSet::with_capacity(copies.len());
    let mut edges: Vec<(Reg, Reg)> = Vec::with_capacity(copies.len());
    let mut reg_to_id: HashMap<Reg, usize> = HashMap::with_capacity(copies.len() * 2);
    let intern_reg = |reg: Reg, map: &mut HashMap<Reg, usize>| -> usize {
        let next = map.len();
        *map.entry(reg).or_insert(next)
    };

    for &(src, dst) in copies {
        if src != dst && seen.insert((src, dst)) {
            let _ = intern_reg(src, &mut reg_to_id);
            let _ = intern_reg(dst, &mut reg_to_id);
            edges.push((src, dst));
        }
    }
    if edges.is_empty() {
        return Ok(Vec::new());
    }

    let num_regs = reg_to_id.len();
    let mut src_use_count = vec![0usize; num_regs];
    let mut writers_of_dst: Vec<Vec<usize>> = vec![Vec::new(); num_regs];
    let mut edge_ids: Vec<(usize, usize)> = Vec::with_capacity(edges.len());

    for (idx, &(src, dst)) in edges.iter().enumerate() {
        let s_id = reg_to_id[&src];
        let d_id = reg_to_id[&dst];
        src_use_count[s_id] += 1;
        writers_of_dst[d_id].push(idx);
        edge_ids.push((s_id, d_id));
    }

    // 2. Kahn ready queue: emit any `(src, dst)` whose `dst` has `0` pending readers.
    let mut done = vec![false; edges.len()];
    let mut queued = vec![false; edges.len()];
    let mut ready: VecDeque<usize> = VecDeque::with_capacity(edges.len());
    for (idx, &(_, d_id)) in edge_ids.iter().enumerate() {
        if src_use_count[d_id] == 0 {
            queued[idx] = true;
            ready.push_back(idx);
        }
    }

    let mut out: Vec<(Reg, Reg)> = Vec::with_capacity(edges.len() + 2);
    let drain_ready = |ready: &mut VecDeque<usize>,
                       done: &mut [bool],
                       queued: &mut [bool],
                       src_use_count: &mut [usize],
                       out: &mut Vec<(Reg, Reg)>| {
        while let Some(idx) = ready.pop_front() {
            if done[idx] {
                continue;
            }
            done[idx] = true;
            out.push(edges[idx]);
            let (s_id, _) = edge_ids[idx];
            src_use_count[s_id] -= 1;
            if src_use_count[s_id] == 0 {
                for &w_idx in &writers_of_dst[s_id] {
                    if !done[w_idx] && !queued[w_idx] {
                        queued[w_idx] = true;
                        ready.push_back(w_idx);
                    }
                }
            }
        }
    };

    drain_ready(
        &mut ready,
        &mut done,
        &mut queued,
        &mut src_use_count,
        &mut out,
    );

    // 3. Break remaining cycles in deterministic `0..edges.len()` order (`N20`).
    let mut writer_cursor = vec![0usize; num_regs];
    let mut validated_temp: Option<Reg> = None;

    for start_idx in 0..edges.len() {
        if done[start_idx] {
            continue;
        }
        let temp = match validated_temp {
            Some(t) => t,
            None => {
                let Some(t) = copy_temp else {
                    return Err(CopyResolveError::CycleNeedsTemp);
                };
                if let Some(&t_id) = reg_to_id.get(&t) {
                    let collides = edges
                        .iter()
                        .enumerate()
                        .any(|(i, _)| !done[i] && (edge_ids[i].0 == t_id || edge_ids[i].1 == t_id));
                    if collides {
                        return Err(CopyResolveError::CycleNeedsTemp);
                    }
                }
                validated_temp = Some(t);
                t
            }
        };

        let (first_src, first_dst) = edges[start_idx];
        let (first_s_id, _) = edge_ids[start_idx];
        done[start_idx] = true;
        src_use_count[first_s_id] -= 1;
        out.push((first_src, temp));

        let mut cur_slot = first_s_id;
        loop {
            let writers = &writers_of_dst[cur_slot];
            let cursor = &mut writer_cursor[cur_slot];
            while *cursor < writers.len() && done[writers[*cursor]] {
                *cursor += 1;
            }
            if *cursor >= writers.len() {
                break;
            }
            let w_idx = writers[*cursor];
            *cursor += 1;
            done[w_idx] = true;
            out.push(edges[w_idx]);
            let (s_id, _) = edge_ids[w_idx];
            src_use_count[s_id] -= 1;
            if src_use_count[s_id] == 0 {
                for &u_idx in &writers_of_dst[s_id] {
                    if !done[u_idx] && !queued[u_idx] {
                        queued[u_idx] = true;
                        ready.push_back(u_idx);
                    }
                }
            }
            cur_slot = s_id;
        }
        out.push((temp, first_dst));
        if src_use_count[first_s_id] == 0 {
            for &u_idx in &writers_of_dst[first_s_id] {
                if !done[u_idx] && !queued[u_idx] {
                    queued[u_idx] = true;
                    ready.push_back(u_idx);
                }
            }
        }
        drain_ready(
            &mut ready,
            &mut done,
            &mut queued,
            &mut src_use_count,
            &mut out,
        );
    }

    Ok(out)
}

/// Lower a resolved `(src, dst)` register copy to [`HbcOp::Mov`] (automatically
/// widened to `MovLong` by `erek_hbc_isa::encode` when `dst.0 > 255 || src.0 > 255`).
#[inline]
#[must_use]
pub const fn emit_reg_copy(src: Reg, dst: Reg) -> HbcOp {
    HbcOp::Mov { dst, src }
}
