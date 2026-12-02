# Can the constant sigma of Theorem 14.10 be made explicit?

Source read: https://github.com/openai/math, folder `lean/OAI/LinearAlgebra/MatrixExponent`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6` (24 November 2026). File and theorem
names below refer to that folder.

## Where sigma comes from

1. `Tagged/Reduction.lean`, `parameters`: the exponent of the list bound is
   eta = s / 15, where s is the exponent in `Tagged.Hard F`.
2. `Diagonal/Broadcast.lean`, `hard_of_resists`: `Tagged.Hard F` (there is s > 0 with every
   tag network of size at least 2^w * w * w^s for large w) is proved by contradiction.
   The failure `bad : not Hard` is used only through `hd bad`, the descent.
3. The failure of Hard is used in exactly two places on this path:
   - `Packing/Beat.lean`, `choose_rotor`, through `frequent_tag`, at the exponent
     zeta = 1 / (b * p), with b = 131 * (D + 1) * (k + 1) = 131 * 9 * 2701 = 3,184,479
     (D = 8, k = degreePower = 2700) and p the first integer with ratio^p < 1/4, where
     ratio is the ratio of the gadget. In this branch `frequent_tag` returns the
     constants A = 1 and C = 1.
   - `BatchDescent/Encoded.lean`, `descent`, through `frequent_tags`, at the exponent
     a / 16, where a = 1 / (2 B) and B = 100 * (1 + b_rec + V + e)
     (`BatchDescent/Compilation.lean`, `compilation_of_encoded`); here b_rec = b_g^t is the
     recipe width built from the gadget width b_g, V = R + c + 5, R = Q + 2c + 10, Q = c + 2,
     c = 3 * lane, and e = 5 * result (from `encoded_of_rules`).
   No other theorem on the path takes the failure of Hard as a hypothesis.
4. "Hard with exponent s" is weaker for smaller s. A failure at s* therefore implies a failure
   at every larger exponent. So the contradiction proof establishes Hard with
   s* = min(zeta, a/16), and then sigma = eta = s*/15. The resistance constants
   (`resists`, `bounded_expansion`, `cube_packets`, `scales`) affect the contradiction but
   not the exponent.

## What is not explicit

zeta and a are explicit arithmetic functions of a few numbers. The numbers that are not
explicit are the gadget width b_g and ratio, and through them t, b_rec, lane and result.
The gadget comes from `Spectral/Packets.lean`, `six_packets`, through
`Spectral/CubeGadget.lean`, `six_site`, and `Spectrum/Gadget.lean`, `powered_gadget`. That
proof uses:

- `uniform_margin`, which covers the asymptotic spectrum of tensors by open sets and takes a
  finite subcover (`compact_points ... elim_finite_subcover`). The integers n, p it returns
  depend on the subcover chosen, and no bound on them is given;
- `strictComparison` (`Spectrum/Comparison.lean`): a strict inequality at every spectral point
  gives a comparison with one constant C, independent of the power. This is a
  Positivstellensatz-type statement, and no bound on C is given.

## Conclusion

- sigma is an explicit function of the constants of one fixed comparison between six-site
  tensors (`sixDemand`, `sixSupply`), namely the width, budget and profile set returned by
  `six_site`.
- Those constants are obtained by compactness of the asymptotic spectrum and a
  Positivstellensatz. The existing proof gives no value for them, and so no value for sigma.
- An explicit sigma would follow from an explicit instance of the six-site comparison, that
  is, an explicit b, C and H with sixDemand^(b z) <= C * sum over H of prod_i sixSupply_i^(h_i z)
  for all z >= 1, with the margin the proof needs. That is a concrete problem about fixed
  small tensors, but it is not solved here.
- Even with explicit gadget constants, sigma would be extremely small: B contains b_rec = b_g^t,
  and the reset parameter D = 8^(2700^t) feeds the lane and result parameters that also enter B.

## Second attempt, 2 December 2026 (evening)

The question was whether either non-effective step can be replaced by an
explicit argument.

1. **The six-site gap (`six_gap`).** For a spectral point `f`, the numbers
   `d(a, b) = log2 f(wire a b 2)` form a pseudometric. `six_gap` shows that the
   two demand lengths `d(A, B) + d(C, D)` cannot equal four times the largest of
   the eight supply lengths. The proof uses one property beyond the triangle
   inequality: Busemann convexity for points at the same fraction of two
   geodesic segments (`Spectral/Transport.lean`, `busemann`, `unique_midpoint`).
   That property is essential. The shortest-path metric of the supply graph
   itself has `d(A, B) = d(C, D) = 2` with every supply edge of length 1, so
   pseudometrics alone give ratio exactly 4 and no gap.

   An explicit gap `d(A, B) + d(C, D) <= 4 - delta` (supply edges normalised to
   at most 1) needs Busemann convexity for points that are only approximately on
   a geodesic. The halving argument in `busemann` uses exact fractions, and no
   such approximate version is stated. We expect a quantitative version along
   the same lines, but it is not written.

2. **The Positivstellensatz (`strictComparison`).** Even with an explicit
   spectral gap, the passage from "strict inequality at every spectral point" to
   a comparison `sixDemand^(b z) <= C * sum ...` with explicit `b` and `C`
   rests on the duality theory of the asymptotic spectrum (compactness and a
   Positivstellensatz). No effective version of that duality is known for this
   semiring. Bypassing it would require an explicit restriction: a network-coding
   scheme that delivers the two demand pairs with fewer than four supply wires
   per block. We found none, and none appears in the literature we checked.

3. **The route of the paper (Theorem 14.10).** There every `sigma < 1/2` is
   admissible if characteristic two has no ports. The randomized weak exponential
   time hypothesis implies that no characteristic has ports
   (OpenAI, Theorem 13.1 of the batch paper). So under that hypothesis every
   `sigma < 1/2` is admissible, as the paper states. Proving the absence of ports
   without a hypothesis is an open question about bounded-degree graphs and
   Poincare inequalities in Hadamard spaces.

**Conclusion.** No unconditional explicit value of sigma is obtained. The
explicit statement available is the conditional one already in the paper: under
the randomized weak exponential time hypothesis, every `sigma < 1/2` works.
