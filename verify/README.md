# Checks on the volume bound used by Theorem 14.10

Theorem 14.10 applies the case t = 1 of Theorem 2.2 of OpenAI, *The matrix
multiplication exponent is nine fourths* (24 November 2026). OpenAI's repository
https://github.com/openai/math contains a formal proof of that statement.

## Revision and statement

- Revision: `3344da59991ed94f9ba711217b29c1d760badfa6` (24 November 2026), toolchain
  `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (`openai_formal/lean-toolchain`, `openai_formal/lake-manifest.json`).
- The statement is `manyList_full` in `openai_formal/Hard.lean`:
  for every finite field F there is eta > 0 such that, for all large w and all t, m with
  1 <= t <= 2^(w^(1+eta)), `Realizes F w t m` implies t * listBits w * w^eta < m.
- `openai_formal/Network.lean` defines the networks: tables on at most three bits
  (`wd a + wd b <= 3`), juxtaposition, summation over joined wires, closing wires into
  cycles, and rewiring by permutation and regrouping. `Realizes F w t m` says that a
  network with v vertices computes the zero-one distinctness function of t lists exactly,
  as a function into F, and m = v + t * listBits w, with listBits w = 2 w 2^w
  (`openai_formal/ListBounds.lean`).

## Comparison with the paper

- Every network built in Proposition 14.9 is a network in this sense: its vertices are
  tables on at most three bits, joined by summation over shared wires.
- m counts vertices and exterior bits, which is at most the volume of the paper (vertices
  plus wires), so the formal statement gives Theorem 14.10 with sigma = eta.
- Proposition 14.9 gives at most N + 4g + 2 vertices, so m <= 2N + 4g + 2 and every circuit
  of the three kinds in Theorem 14.10 has more than (N w^eta - 2N - 2)/4 gates.
- The formal statement holds over every finite field with no case distinction on ports.

## Text audit

`audit_closure.py` follows the imports from `Hard.lean`. The closure has 309 modules and
168,333 lines, and imports only Lean and Mathlib from outside. After comments are removed,
none of the 309 files contains `sorry`, `admit`, an `axiom` declaration, `native_decide`,
`implemented_by`, `@[extern]`, `unsafe`, `opaque`, `skipKernelTC` or `ofReduceBool`. The
module list is `manylist_closure.json`. This is a text search, not a kernel check.

## Rebuilding

The development was not rebuilt here: the Mathlib cache server was not reachable from the
build machine. On a machine with network access and about 15 GB of free disk:

```
git clone --depth 1 https://github.com/openai/math
cd math/lean
lake exe cache get
lake build OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
echo 'import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
#print axioms OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full' > Axioms.lean
lake env lean Axioms.lean
```

The expected output lists only `propext`, `Classical.choice` and `Quot.sound`.

## Explicit sigma

`explicit_sigma.md` traces the exponent through the formal proof. The exponent is explicit as
a function of one fixed six-site tensor comparison. The constants of that comparison come from
compactness of the asymptotic spectrum of tensors and a Positivstellensatz-type comparison, so
the proof gives no numerical value of sigma.
