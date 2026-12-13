//! Production (untrusted, hax-checked) implementation of the SMIR binary
//! operation semantics — the Rust mirror of `Revold/Smir/Exec.lean`'s
//! `evalBin`.
//!
//! Discipline (PLAN.md §3.6): total-Rust subset only — no `&mut` aliasing,
//! no `impl Trait`, no unbounded loops — so `cargo hax into lean` succeeds
//! and each function can be proven equivalent to its Lean specification.

#![forbid(unsafe_code)]

use hax_lib as hax;

/// SMIR binary operations (mirror of `Revold.Smir.BinOp`).
pub enum BinOp {
    Add,
    Sub,
    Mul,
    /// trapping: divisor zero and INT_MIN / -1
    DivS,
    /// trapping: divisor zero
    DivU,
    /// trapping: divisor zero
    RemS,
    /// trapping: divisor zero
    RemU,
    And,
    Or,
    Xor,
    Shl,
    ShrS,
    ShrU,
}

impl Clone for BinOp {
    fn clone(&self) -> BinOp {
        *self
    }
}
impl Copy for BinOp {}
impl PartialEq for BinOp {
    fn eq(&self, other: &BinOp) -> bool {
        matches!(
            (self, other),
            (BinOp::Add, BinOp::Add)
                | (BinOp::Sub, BinOp::Sub)
                | (BinOp::Mul, BinOp::Mul)
                | (BinOp::DivS, BinOp::DivS)
                | (BinOp::DivU, BinOp::DivU)
                | (BinOp::RemS, BinOp::RemS)
                | (BinOp::RemU, BinOp::RemU)
                | (BinOp::And, BinOp::And)
                | (BinOp::Or, BinOp::Or)
                | (BinOp::Xor, BinOp::Xor)
                | (BinOp::Shl, BinOp::Shl)
                | (BinOp::ShrS, BinOp::ShrS)
                | (BinOp::ShrU, BinOp::ShrU)
        )
    }
}
impl Eq for BinOp {}

/// Result of one binary operation: a value or a trap.
pub enum Res1 {
    Val(u32),
    /// the binop layer only produces these two traps
    TrapDivByZero,
    TrapIntOverflow,
}

/// Evaluate a 32-bit binary operation — the Rust mirror of
/// `Revold.Smir.evalBin` restricted to i32. Trapping variants use the WASM
/// conventions (divisor zero; signed `INT_MIN / -1` overflow).
#[hax::requires(true)]
pub fn eval_bin_i32(op: BinOp, a: u32, b: u32) -> Res1 {
    match op {
        BinOp::Add => Res1::Val(a.wrapping_add(b)),
        BinOp::Sub => Res1::Val(a.wrapping_sub(b)),
        BinOp::Mul => Res1::Val(a.wrapping_mul(b)),
        BinOp::DivS => {
            if b == 0 {
                Res1::TrapDivByZero
            } else if a == 0x80000000 && b == 0xFFFFFFFF {
                Res1::TrapIntOverflow
            } else {
                Res1::Val(((a as i32) / (b as i32)) as u32)
            }
        }
        BinOp::DivU => {
            if b == 0 {
                Res1::TrapDivByZero
            } else {
                Res1::Val(a / b)
            }
        }
        BinOp::RemS => {
            if b == 0 {
                Res1::TrapDivByZero
            } else {
                // WASM rem_s: INT_MIN rem -1 = 0 (defined, no trap). Rust
                // panics there with plain %; restate as a - (a/b)*b with
                // wrapping ops, which is total and matches the semantics.
                let ai = a as i32;
                let bi = b as i32;
                if ai == i32::MIN && bi == -1 {
                    // INT_MIN rem -1 = 0 in WASM (no trap; only div_s traps)
                    Res1::Val(0)
                } else {
                    let q = ai / bi;
                    Res1::Val(ai.wrapping_sub(q.wrapping_mul(bi)) as u32)
                }
            }
        }
        BinOp::RemU => {
            if b == 0 {
                Res1::TrapDivByZero
            } else {
                Res1::Val(a % b)
            }
        }
        BinOp::And => Res1::Val(a & b),
        BinOp::Or => Res1::Val(a | b),
        BinOp::Xor => Res1::Val(a ^ b),
        BinOp::Shl => Res1::Val(a << (b % 32)),
        BinOp::ShrU => Res1::Val(a >> (b % 32)),
        BinOp::ShrS => Res1::Val((((a as i32) >> (b % 32)) as u32)),
    }
}

/// Evaluate a 64-bit binary operation — the i64 half of the mirror.
#[hax::requires(true)]
pub fn eval_bin_i64(op: BinOp, a: u64, b: u64) -> Option<u64> {
    match op {
        BinOp::Add => Some(a.wrapping_add(b)),
        BinOp::Sub => Some(a.wrapping_sub(b)),
        BinOp::Mul => Some(a.wrapping_mul(b)),
        BinOp::DivS => {
            if b == 0 || (a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF) {
                None
            } else {
                Some(((a as i64) / (b as i64)) as u64)
            }
        }
        BinOp::DivU => {
            if b == 0 {
                None
            } else {
                Some(a / b)
            }
        }
        BinOp::RemS => {
            if b == 0 {
                None
            } else {
                let ai = a as i64;
                let bi = b as i64;
                if ai == i64::MIN && bi == -1 {
                    Some(0)
                } else {
                    let q = ai / bi;
                    Some(ai.wrapping_sub(q.wrapping_mul(bi)) as u64)
                }
            }
        }
        BinOp::RemU => {
            if b == 0 {
                None
            } else {
                Some(a % b)
            }
        }
        BinOp::And => Some(a & b),
        BinOp::Or => Some(a | b),
        BinOp::Xor => Some(a ^ b),
        BinOp::Shl => Some(a << ((b % 64) as u32)),
        BinOp::ShrU => Some(a >> ((b % 64) as u32)),
        BinOp::ShrS => Some((((a as i64) >> ((b % 64) as u32)) as u64)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_wraps() {
        assert!(matches!(
            eval_bin_i32(BinOp::Add, u32::MAX, 1),
            Res1::Val(0)
        ));
    }

    #[test]
    fn div_s_traps() {
        assert!(matches!(
            eval_bin_i32(BinOp::DivS, 1, 0),
            Res1::TrapDivByZero
        ));
        assert!(matches!(
            eval_bin_i32(BinOp::DivS, 0x80000000, 0xFFFFFFFF),
            Res1::TrapIntOverflow
        ));
        assert!(matches!(eval_bin_i32(BinOp::DivS, 7, 2), Res1::Val(3)));
        // -7 / 2 = -3 (truncation toward zero) = 0xFFFFFFFD
        assert!(matches!(
            eval_bin_i32(BinOp::DivS, 0xFFFFFFF9u32, 2),
            Res1::Val(0xFFFFFFFDu32)
        ));
    }

    #[test]
    fn rem_s_int_min() {
        // INT_MIN rem -1 = 0, no trap
        assert!(matches!(
            eval_bin_i32(BinOp::RemS, 0x80000000, 0xFFFFFFFF),
            Res1::Val(0)
        ));
    }

    #[test]
    fn shifts_wrap_count() {
        assert!(matches!(eval_bin_i32(BinOp::Shl, 1, 33), Res1::Val(2)));
        assert!(matches!(
            eval_bin_i32(BinOp::ShrU, 0x80000000, 31),
            Res1::Val(1)
        ));
        // arithmetic: -8 >> 1 = -4
        // -8 >> 1 arithmetic = -4 = 0xFFFFFFFC
        assert!(matches!(
            eval_bin_i32(BinOp::ShrS, 0xFFFFFFF8u32, 1),
            Res1::Val(0xFFFFFFFCu32)
        ));
    }

    #[test]
    fn i64_rem_s_int_min() {
        assert!(matches!(
            eval_bin_i64(BinOp::RemS, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF),
            Some(0)
        ));
    }

    #[test]
    fn i64_div_s_traps() {
        assert!(eval_bin_i64(BinOp::DivS, 1, 0).is_none());
        assert!(eval_bin_i64(BinOp::DivS, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF).is_none());
    }
}

impl PartialEq for Res1 {
    fn eq(&self, other: &Res1) -> bool {
        match (self, other) {
            (Res1::Val(a), Res1::Val(b)) => a == b,
            (Res1::TrapDivByZero, Res1::TrapDivByZero) => true,
            (Res1::TrapIntOverflow, Res1::TrapIntOverflow) => true,
            _ => false,
        }
    }
}
impl Eq for Res1 {}

impl Clone for Res1 {
    fn clone(&self) -> Res1 {
        *self
    }
}
impl Copy for Res1 {}
