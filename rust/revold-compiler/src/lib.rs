//! Production (untrusted, hax-checked) passes of the revold compiler.
//!
//! Discipline (PLAN.md §3.6): everything here stays in the total-Rust subset —
//! no `&mut` aliasing, no `impl Trait`, no unbounded loops — so `cargo hax
//! into lean` succeeds and each pass can be proven equivalent to its Lean
//! specification. This file is the Phase 0 smoke test for that pipeline.

#![forbid(unsafe_code)]

use hax_lib as hax;

pub mod smir_ops;
pub use smir_ops::*;

/// Toy total-Rust function exercising the hax pipeline: wraps-with-truncation
/// addition over u32, mirroring WASM i32.add wrap semantics.
#[hax::requires(true)]
#[hax::ensures(|result| result == a.wrapping_add(b))]
pub fn i32_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[cfg(test)]
mod tests {
    use super::i32_add;

    #[test]
    fn wraps_like_wasm() {
        assert_eq!(i32_add(u32::MAX, 1), 0);
        assert_eq!(i32_add(2, 3), 5);
    }
}
