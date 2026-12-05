//! Pure-Rust Fenwick-tree branch-relaxation & far-jump trampoline regression
//! suite (Issue #43 `R1-C2`, `R1-6`, `N20`).
//!
//! C++ FFI differential oracle suites live in `oracles/abc-cpp/`
//! (`./scripts/test-local.sh oracle`).

use erek_abc::isa::{Bytecode, Label, Reg, decode, encode, insn};

type JumpSpec = (fn(Label) -> Bytecode, Option<&'static str>);

/// Returns `(jump_builder, expected_inverted_mnemonic_if_trampoline)` for all 17 jump mnemonics.
fn all_17_jump_builders() -> [JumpSpec; 17] {
    [
        (insn::Jmp::new, None),
        (insn::Jeqz::new, None),
        (insn::Jnez::new, None),
        (insn::Jstricteqz::new, Some("jnstricteqz")),
        (insn::Jnstricteqz::new, Some("jstricteqz")),
        (insn::Jeqnull::new, Some("jnenull")),
        (insn::Jnenull::new, Some("jeqnull")),
        (insn::Jstricteqnull::new, Some("jnstricteqnull")),
        (insn::Jnstricteqnull::new, Some("jstricteqnull")),
        (insn::Jequndefined::new, Some("jneundefined")),
        (insn::Jneundefined::new, Some("jequndefined")),
        (insn::Jstrictequndefined::new, Some("jnstrictequndefined")),
        (insn::Jnstrictequndefined::new, Some("jstrictequndefined")),
        (|l| insn::Jeq::new(Reg(5), l), Some("jne")),
        (|l| insn::Jne::new(Reg(5), l), Some("jeq")),
        (|l| insn::Jstricteq::new(Reg(5), l), Some("jnstricteq")),
        (|l| insn::Jnstricteq::new(Reg(5), l), Some("jstricteq")),
    ]
}

/// Regression test for Issue #43 (`R1-C2`):
/// All 17 jump mnemonics succeed across BOTH forward and backward `> 40 KiB`
/// distances (`40,000` `ldundefined` instructions), return
/// `offsets.len() == instructions.len()`, and `decode` cleanly resolves both
/// the inverted skip branch and the `jmp.32` target instruction.
#[test]
fn issue_43_all_17_jump_mnemonics_over_40kib_forward_and_backward() {
    let filler = 40_000usize;
    let builders = all_17_jump_builders();
    assert_eq!(builders.len(), 17);

    for &(mk, expected_inv) in &builders {
        let probe = mk(Label(0));
        let mnem = probe.mnemonic();

        // --- Forward > 40 KiB ---
        let mut fwd = Vec::with_capacity(filler + 2);
        fwd.push(mk(Label((filler + 1) as u32)));
        fwd.resize(filler + 1, insn::Ldundefined::new());
        fwd.push(insn::Returnundefined::new());

        let (fwd_bytes, fwd_offsets) = encode(&fwd).expect("forward >40 KiB encode must succeed");
        assert_eq!(
            fwd_offsets.len(),
            fwd.len(),
            "{mnem} forward offsets length"
        );
        assert_eq!(fwd_offsets[0], 0);

        let fwd_dec = decode(&fwd_bytes).expect("forward >40 KiB decode must succeed");
        match expected_inv {
            None => {
                assert_eq!(fwd_dec.len(), fwd.len(), "{mnem} native imm32 insn count");
                assert_eq!(fwd_offsets[1], 5, "{mnem} native imm32 must be 5 bytes");
                assert_eq!(fwd_dec[0].0.jump_label(), Some(Label((filler + 1) as u32)));
                assert_eq!(
                    fwd_dec[filler + 1],
                    (Bytecode::Returnundefined, fwd_offsets[filler + 1])
                );
            }
            Some(inv_mnem) => {
                assert_eq!(fwd_dec.len(), fwd.len() + 1, "{mnem} trampoline insn count");
                assert_eq!(fwd_dec[0].0.mnemonic(), inv_mnem);
                // Inverted branch skips `jmp.32` (index 1) and lands on index 2 (`fwd_offsets[1]`).
                assert_eq!(fwd_dec[0].0.jump_label(), Some(Label(2)));
                assert_eq!(fwd_dec[2], (Bytecode::Ldundefined, fwd_offsets[1]));
                // `jmp.32` at index 1 lands on `Returnundefined` at `filler + 2`.
                assert_eq!(fwd_dec[1].0, Bytecode::Jmp(Label((filler + 2) as u32)));
                assert_eq!(
                    fwd_dec[filler + 2],
                    (Bytecode::Returnundefined, fwd_offsets[filler + 1])
                );
            }
        }

        // --- Backward > 40 KiB ---
        let mut bwd = Vec::with_capacity(filler + 3);
        bwd.push(insn::Nop::new()); // index 0: backward jump target
        bwd.resize(filler + 1, insn::Ldundefined::new());
        bwd.push(mk(Label(0))); // index filler + 1: >40 KiB backward jump
        bwd.push(insn::Returnundefined::new()); // index filler + 2: fallthrough target

        let (bwd_bytes, bwd_offsets) = encode(&bwd).expect("backward >40 KiB encode must succeed");
        assert_eq!(
            bwd_offsets.len(),
            bwd.len(),
            "{mnem} backward offsets length"
        );

        let bwd_dec = decode(&bwd_bytes).expect("backward >40 KiB decode must succeed");
        assert_eq!(bwd_dec[0], (Bytecode::Nop, 0));
        match expected_inv {
            None => {
                assert_eq!(bwd_dec.len(), bwd.len());
                assert_eq!(bwd_dec[filler + 1].0.jump_label(), Some(Label(0)));
                assert_eq!(
                    bwd_dec[filler + 2],
                    (Bytecode::Returnundefined, bwd_offsets[filler + 2])
                );
            }
            Some(inv_mnem) => {
                assert_eq!(bwd_dec.len(), bwd.len() + 1);
                assert_eq!(bwd_dec[filler + 1].1, bwd_offsets[filler + 1]);
                assert_eq!(bwd_dec[filler + 1].0.mnemonic(), inv_mnem);
                // Inverted branch skips `jmp.32` (at filler + 2) and lands on `Returnundefined` (at filler + 3).
                assert_eq!(
                    bwd_dec[filler + 1].0.jump_label(),
                    Some(Label((filler + 3) as u32))
                );
                assert_eq!(bwd_dec[filler + 2].0, Bytecode::Jmp(Label(0)));
                assert_eq!(
                    bwd_dec[filler + 3],
                    (Bytecode::Returnundefined, bwd_offsets[filler + 2])
                );
            }
        }
    }
}

/// Domino-cascade relaxation tests right at the exact `imm8` (`-128..=127`) boundary.
#[test]
fn domino_cascade_forward_and_backward_at_imm8_boundary() {
    // --- Forward domino chain ---
    // Build J0 -> T0 (spanning J1), J1 -> T1 (spanning J2), J2 -> T2.
    // Layout indices:
    //   0: J0(target = 126)  [2B initially]
    //   1: J1(target = 127)  [2B initially]
    //   2: J2(target = 2 + 2 + extra + 123) [2B initially]
    // Let's construct exact 1-byte `Ldundefined` runs so at tier 0:
    //   J0 is at off=0, spans J0(2) + J1(2) + J2(2) + 121 * 1B = 127 bytes -> T0 at index 124 (off=127).
    //   J1 is at off=2, spans J1(2) + J2(2) + 121 * 1B + 2 * 1B = 127 bytes -> T1 at index 126 (off=129).
    //   J2 is at off=4, spans J2(2) + (125 + trigger) * 1B = 127 + trigger bytes!
    for trigger in [0usize, 1] {
        let mut prog = Vec::new();
        prog.push(insn::Jeqz::new(Label(124))); // idx 0: off 0 -> idx 124 (off 4 + 123 = 127 at tier 0)
        prog.push(insn::Jeqz::new(Label(126))); // idx 1: off 2 -> idx 126 (off 4 + 125 = 129, disp=127 at tier 0)
        prog.push(insn::Jeqz::new(Label((128 + trigger) as u32))); // idx 2: off 4 -> off 4 + 2 + 125 + trigger = 131 + trigger (disp = 127 + trigger)
        for _ in 0..(126 + trigger) {
            prog.push(insn::Ldundefined::new()); // indices 3 .. 129 + trigger
        }
        prog.push(insn::Returnundefined::new());

        let (bytes, offsets) = encode(&prog).unwrap();
        let dec = decode(&bytes).unwrap();
        assert_eq!(dec.len(), prog.len());
        for (orig, (d, _)) in prog.iter().zip(&dec) {
            assert_eq!(orig, d);
        }

        let j0_sz = offsets[1] - offsets[0];
        let j1_sz = offsets[2] - offsets[1];
        let j2_sz = offsets[3] - offsets[2];
        if trigger == 0 {
            // Exact 127-byte displacements: zero widening occurs!
            assert_eq!((j0_sz, j1_sz, j2_sz), (2, 2, 2));
        } else {
            // J2 = 128 -> widens to 3B -> pushes J1 to 128 -> widens to 3B -> pushes J0 to 128 -> widens to 3B!
            assert_eq!((j0_sz, j1_sz, j2_sz), (3, 3, 3));
        }
    }

    // --- Backward domino chain at `-128` (`i8::MIN`) ---
    // Target T2 at idx 0 (off 0), T1 at idx 2 (off 2), T0 at idx 4 (off 4).
    // Backward jumps:
    //   B0 at idx (4 + (128 + trigger)): at tier 0, off(B0) = 4 + 128 + trigger = 132 + trigger,
    //     target T0 at off 4 -> disp = 4 - (132 + trigger) = -128 - trigger.
    //   B1 right after B0 (off = off(B0) + sz(B0)): targets idx (2 + trigger) at off (2 + trigger):
    //     at tier 0, off(B1) = 134 + trigger, disp = (2 + trigger) - (134 + trigger) = -132? Wait:
    //     to make disp(B1) == -128 at tier 0, target B1 at idx (6 + trigger) (off = 6 + trigger):
    //     (6 + trigger) - (134 + trigger) = -128! When B0 widens 2->3, off(B1) becomes 135 + trigger,
    //     so disp(B1) becomes -129 -> widens B1 2->3!
    //   B2 right after B1: at tier 0, off(B2) = 136 + trigger; target idx (8 + trigger) (off = 8 + trigger):
    //     disp(B2) = -128 at tier 0, and becomes -129 when B1 widens!
    for trigger in [0usize, 1] {
        let b0_idx = 132 + trigger;
        let b1_idx = b0_idx + 1;
        let b2_idx = b0_idx + 2;
        let mut prog = vec![insn::Ldundefined::new(); b2_idx + 2];
        prog[b0_idx] = insn::Jnez::new(Label(4));
        prog[b1_idx] = insn::Jnez::new(Label((6 + trigger) as u32));
        prog[b2_idx] = insn::Jnez::new(Label((8 + trigger) as u32));
        prog[b2_idx + 1] = insn::Returnundefined::new();

        let (bytes, offsets) = encode(&prog).unwrap();
        let dec = decode(&bytes).unwrap();
        assert_eq!(dec.len(), prog.len());
        for (orig, (d, _)) in prog.iter().zip(&dec) {
            assert_eq!(orig, d);
        }

        let b0_sz = offsets[b0_idx + 1] - offsets[b0_idx];
        let b1_sz = offsets[b1_idx + 1] - offsets[b1_idx];
        let b2_sz = offsets[b2_idx + 1] - offsets[b2_idx];
        if trigger == 0 {
            assert_eq!((b0_sz, b1_sz, b2_sz), (2, 2, 2));
        } else {
            assert_eq!((b0_sz, b1_sz, b2_sz), (3, 3, 3));
        }
    }
}

/// Terminal widened conditional jump (`R1-6`): when a `> 32 KiB` backward
/// conditional jump requiring an inverted-branch + `jmp.32` trampoline is
/// the FINAL instruction in `instructions`, `encode` appends a 1-byte `nop`
/// landing pad so the inverted skip branch lands on a valid instruction
/// boundary and `decode` succeeds.
#[test]
fn terminal_widened_conditional_jumps_decode_cleanly() {
    let filler = 40_000usize;
    for &(mk, expected_inv) in &all_17_jump_builders() {
        let mut prog = Vec::with_capacity(filler + 2);
        prog.push(insn::Returnundefined::new()); // index 0: backward target
        prog.resize(filler + 1, insn::Ldundefined::new());
        prog.push(mk(Label(0))); // final instruction!

        let (bytes, offsets) = encode(&prog).expect("terminal >40 KiB jump encode must succeed");
        assert_eq!(offsets.len(), prog.len());
        let dec = decode(&bytes).expect("terminal >40 KiB jump must decode without OOB target");
        match expected_inv {
            None => {
                assert_eq!(dec.len(), prog.len());
                assert_eq!(dec.last().unwrap().0.jump_label(), Some(Label(0)));
            }
            Some(inv_mnem) => {
                assert_eq!(dec.len(), prog.len() + 2);
                let inv_idx = filler + 1;
                assert_eq!(dec[inv_idx].0.mnemonic(), inv_mnem);
                assert_eq!(
                    dec[inv_idx].0.jump_label(),
                    Some(Label((inv_idx + 2) as u32))
                );
                assert_eq!(dec[inv_idx + 1].0, Bytecode::Jmp(Label(0)));
                assert_eq!(dec[inv_idx + 2].0, Bytecode::Nop);
            }
        }
    }
}
