<p align="center"><img src="assets/banner.svg" alt="Superlinear Circuit Lower Bounds for Element Distinctness" width="100%"></p>

<p align="center">
  <a href="https://doi.org/10.20944/preprints202611.0576.v4"><img src="https://img.shields.io/badge/paper-Preprints_202611.0576-f472b6?style=for-the-badge" alt="paper"></a>
  <img src="https://img.shields.io/badge/Lean_4-56_theorems-7c5cff?style=for-the-badge" alt="Lean 4">
  <img src="https://img.shields.io/badge/Julia-51_checks-34d399?style=for-the-badge" alt="Julia">
  <img src="https://img.shields.io/badge/license-MIT-f59e0b?style=for-the-badge" alt="MIT">
</p>

# Superlinear Circuit Lower Bounds for Element Distinctness

**Deep Bhattacharjee** (ORCID [0000-0003-0466-750X](https://orcid.org/0000-0003-0466-750X))

Paper: Preprints 202611.0576 ([version 4](https://doi.org/10.20944/preprints202611.0576.v4); theorem numbers below follow the next version, whose Section 15 is new).

## Closure map

<p align="center"><a href="assets/closure_map.png"><img src="assets/closure_map.png" alt="Closure map of the results" width="100%"></a></p>

Each row runs from cited results (orange; several are 2026 claims that have not been refereed) through the theorems proved in the paper (blue) to their corollaries (green). The red boxes lie beyond every chain; Proposition 15.16 shows that no oracle-free statement (GRH, a zero-free region, a Hodge, Lehmer or Yang–Mills estimate) can reach them through a relativizing argument.

## Results

| Proved | Beyond these methods |
| :--- | :--- |
| Element distinctness on N input bits, a function in P, needs Ω(N (log N)<sup>σ</sup>) gates in circuits of fan-in two, and so do its unambiguous and parity circuits (Theorem 14.10; the volume bound it applies is due to OpenAI, is derived in Appendix D, and has a machine-checked proof in OpenAI's repository; the same consequence was observed independently by D. Weis and G. Arnon on 25 November 2026) | Superpolynomial lower bounds for any function in NP |
| A circuit of g fan-in-two gates becomes a trivalent tensor network of volume at most 3N + 10g + 4 (Proposition 14.9) | Bounds beyond N (log N)<sup>1/2</sup> by these methods |
| Encodings that write the input words into the names of CNF variables cannot carry the bound to 3-SAT (Proposition 14.13) | An unconditional explicit value of σ |
| An explicit F<sub>2</sub>-linear map on n bits needs Ω(n (log n)<sup>1/2</sup>) XOR gates (Proposition 5.2, from OpenAI's Fourier theorem) | Lower bounds for circuits with AND or OR gates computing linear maps |
| Over gates of fan-in N<sup>1−δ</sup>, a language in E<sup>NP</sup> needs c(δ) N (log N)<sup>1/2</sup> wires in circuits, unambiguous circuits and integer tensor networks (Theorems B, E) | P versus NP |
| A language in S<sub>2</sub>E needs (F − 2) 2<sup>N−F</sup> wires, F = ⌊N<sup>1−δ</sup>⌋, which is asymptotically optimal (Theorem 13.5) | |
| Tensor-network contraction at degree s<sup>1−δ</sup>, and counting for these circuits in time 2<sup>O(s/(log s)<sup>1/2</sup>)</sup> (Theorem A) | |
| Tree encodings of weighted gates need degree close to the weight length (Theorem 14.4) | |
| Either σ = 0.49 for element distinctness, or 3-SAT with linearly many clauses has randomized algorithms of time 2<sup>n<sup>1−η</sup></sup> (Theorem I = 15.13; ports give fast linear 3-SAT, Proposition 15.12) | |
| A language in linear space needs Ω(N (log N)<sup>1/88</sup>) wires over gates of bounded fan-in and weight, at every large length (Theorem H = 15.7, transferring Williams' theorem of 13 December 2026) | Fan-in N<sup>1−δ</sup> in linear space |
| A zero-free half-plane Re s > θ for Dirichlet L-functions gives a prime character non-residue ≪ (log q log log q)<sup>1/(1−θ)</sup>; with the claimed θ = 7/8, ≪ (log q)<sup>8+ε</sup> and deterministic square roots modulo primes (Theorem J = 15.18, Corollary 15.19) | |
| Combinations with 2026 claims: optimal hardness for every CSP from the claimed Unique Games theorem, deterministic irreducible polynomials over F<sub>p</sub>, infinitely-often subexponential identity testing from VP ≠ VNP (Corollaries 15.20–15.22) | |

| Folder | Contents | Run |
| :--- | :--- | :--- |
| [`lean/`](lean) | Lean 4 project over Mathlib: the counting network, the constants, and the tag test and arithmetic of Section 14.12; axiom audit | `cd lean && lake exe cache get && lake build && lake env lean audit.lean` |
| [`julia/`](julia) | finite statements and constants, including Proposition 14.9 and Lemma D.2 | `julia julia/run_all.jl` |
| [`verify/`](verify) | comparison of OpenAI's formal list bound with Appendix D, and a text audit of the 309 files it depends on | `python3 verify/audit_closure.py PATH/math/lean` |
| [`paper2/`](paper2) | Lean 4 and Julia checks for Section 12 (integer networks and unambiguous circuits) | see [`paper2/README.md`](paper2/README.md) |

The Lean project builds without unproved statements and without added axioms; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/audit.out`). The Julia programs use only the standard library and exact arithmetic, with 512-bit floating point only where square roots, logarithms or π occur (see `julia/run_all.out`).

Contact: egspl@proton.me.
