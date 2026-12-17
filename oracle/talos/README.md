# Talos WebAssembly oracle

Talos is an **external differential oracle**, not part of Revold's trusted
computing base. Revold does not import, vendor, or link Talos into its Lean
library. The oracle is run separately against the same Wasm fixtures and its
observable outcomes are compared with Revold's L0/SMIR results.

The pinned revision is recorded in [`PIN`](./PIN). The checker expects a
checkout at `../talos` by default; override it with `TALOS_DIR`:

```sh
TALOS_DIR=/path/to/talos sh oracle/talos/check.sh
```

The checker fails closed when the checkout is absent or at a different
revision. It builds/runs Talos' interpreter and checks the signed-integer trap
fixtures, including the distinction that signed remainder of `INT_MIN` by
`-1` returns zero while signed division traps.

Talos is AGPL-3.0. Keeping it outside the Revold checkout and using it only as
an oracle avoids making it a Revold dependency; distribution and CI policy
still need to account for the separately obtained oracle source.
