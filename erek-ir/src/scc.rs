//! Iterative Tarjan Strongly Connected Components (`O(V + E)` time, `O(1)` call
//! stack, `N20` deterministic reverse-topological ordering).

struct TarjanFrame<It> {
    v: u32,
    iter: It,
}

/// Compute all Strongly Connected Components over nodes `0..node_count` using
/// Tarjan's algorithm on an explicit heap frame stack (`0` call-stack recursion).
///
/// Out-of-bounds successor indices (`>= node_count` or `u32::MAX`) are safely
/// ignored. Components are returned in standard Tarjan **reverse topological
/// order** (sink SCCs first; iterating `.rev()` yields topological order from
/// roots to sinks), with vertices inside each SCC ordered by discovery index.
#[must_use]
pub fn tarjan_scc<F, I>(node_count: usize, mut succs: F) -> Vec<Vec<u32>>
where
    F: FnMut(u32) -> I,
    I: IntoIterator<Item = u32>,
{
    if node_count == 0 {
        return Vec::new();
    }

    const UNVISITED: u32 = u32::MAX;
    let mut index_of = vec![UNVISITED; node_count];
    let mut lowlink = vec![0u32; node_count];
    let mut on_stack = vec![false; node_count];
    let mut scc_stack: Vec<u32> = Vec::with_capacity(node_count);
    let mut dfs_stack: Vec<TarjanFrame<I::IntoIter>> = Vec::new();
    let mut sccs: Vec<Vec<u32>> = Vec::new();
    let mut next_index = 0u32;

    for start in 0..node_count {
        if index_of[start] != UNVISITED {
            continue;
        }
        let s = start as u32;
        index_of[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        on_stack[start] = true;
        scc_stack.push(s);
        dfs_stack.push(TarjanFrame {
            v: s,
            iter: succs(s).into_iter(),
        });

        while let Some(frame) = dfs_stack.last_mut() {
            let v = frame.v;
            let v_idx = v as usize;
            let mut descend_to: Option<u32> = None;

            for w in frame.iter.by_ref() {
                let w_idx = w as usize;
                if w == UNVISITED || w_idx >= node_count {
                    continue;
                }
                if index_of[w_idx] == UNVISITED {
                    descend_to = Some(w);
                    break;
                } else if on_stack[w_idx] && index_of[w_idx] < lowlink[v_idx] {
                    lowlink[v_idx] = index_of[w_idx];
                }
            }

            if let Some(w) = descend_to {
                let w_idx = w as usize;
                index_of[w_idx] = next_index;
                lowlink[w_idx] = next_index;
                next_index += 1;
                on_stack[w_idx] = true;
                scc_stack.push(w);
                let w_iter = succs(w).into_iter();
                dfs_stack.push(TarjanFrame { v: w, iter: w_iter });
                continue;
            }

            dfs_stack.pop();
            if let Some(parent) = dfs_stack.last() {
                let p_idx = parent.v as usize;
                if lowlink[v_idx] < lowlink[p_idx] {
                    lowlink[p_idx] = lowlink[v_idx];
                }
            }
            if lowlink[v_idx] == index_of[v_idx] {
                let mut comp = Vec::new();
                while let Some(w) = scc_stack.pop() {
                    on_stack[w as usize] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                comp.reverse();
                sccs.push(comp);
            }
        }
    }

    sccs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tarjan_scc_dag_cycles_and_out_of_bounds_edges() {
        assert!(tarjan_scc(0, |_| core::iter::empty::<u32>()).is_empty());

        // 0 -> 1 -> 2 -> 1 (cycle {1, 2}), 2 -> 3 (sink 3), plus 4 -> 0 (root 4).
        let adj: [Vec<u32>; 5] = [vec![1, 99, u32::MAX], vec![2], vec![1, 3], vec![], vec![0]];
        let sccs = tarjan_scc(5, |u| adj[u as usize].iter().copied());
        // Sink 3 first, then {1, 2}, then 0, then 4!
        assert_eq!(sccs, vec![vec![3], vec![1, 2], vec![0], vec![4]]);
    }

    #[test]
    fn tarjan_scc_100k_chain_within_256_kib_stack() {
        let handle = std::thread::Builder::new()
            .name("scc-256k".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let n = 100_000usize;
                let sccs = tarjan_scc(n, |u| {
                    let next = u + 1;
                    (next < n as u32).then_some(next)
                });
                assert_eq!(sccs.len(), n);
                assert_eq!(sccs[0], vec![(n - 1) as u32]);
                assert_eq!(sccs[n - 1], vec![0]);
            })
            .unwrap();
        handle.join().unwrap();
    }
}
