/-
(g) Element distinctness: the finite combinatorics of the tag test
(Lemma D.2) and the arithmetic of Theorem 14.10.

The volume bound for trivalent networks that Theorem 14.10 applies is
cited in the paper and derived in its Appendix D; it is not formalised here.
-/
import Mathlib

namespace PvsNP

open Finset

/-- `n_w = 2w 2^w` equals `4N(h+1)` with `w = h+1`, `N = 2^h`. -/
theorem nw_eq (h : ℕ) : 2 * (h + 1) * 2 ^ (h + 1) = 4 * 2 ^ h * (h + 1) := by
  ring

/-- `2w <= 2^w` for `w >= 1`. -/
theorem two_mul_le_two_pow (w : ℕ) (hw : 1 ≤ w) : 2 * w ≤ 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      rw [pow_succ]
      omega

/-- `N = 2w 2^w <= 2^(2w)` for `w >= 1`, so `w >= (log₂ N)/2`. -/
theorem nw_le_four_pow (w : ℕ) (hw : 1 ≤ w) : 2 * w * 2 ^ w ≤ 2 ^ (2 * w) := by
  have h := two_mul_le_two_pow w hw
  calc 2 * w * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h
    _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]

/-- Test 1 of the tag test: the words `(0, j_i)` for the records and `(1, j)` for
the addresses are pairwise distinct exactly when `i ↦ j_i` is injective. -/
theorem tag_test_one {n : ℕ} (f : Fin n → Fin n) :
    Function.Injective
        (Sum.elim (fun i => (false, f i)) (fun j => (true, j)) : Fin n ⊕ Fin n → Bool × Fin n) ↔
      Function.Injective f := by
  constructor
  · intro h i i' hii
    have := @h (Sum.inl i) (Sum.inl i') (by simp [hii])
    simpa using this
  · intro hf x y hxy
    rcases x with i | j <;> rcases y with i' | j' <;> simp at hxy
    · rw [hf hxy]
    · rw [hxy]

/-- On `Fin n`, an injective tag map is a permutation. -/
theorem tag_injective_iff_bijective {n : ℕ} (f : Fin n → Fin n) :
    Function.Injective f ↔ Function.Bijective f :=
  Finite.injective_iff_bijective

/-- Test 2, one address: the reserve word (weight `1`) never collides, and the
comparison word (weight `-1`) collides exactly when `x = y`. -/
theorem tag_test_two_address {α : Type*} [DecidableEq α] (x y : α) :
    (1 : ℤ) * 1 + (-1) * (if x = y then 0 else 1) = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [h]

/-- The sum over the selector bits factorises over the addresses. -/
theorem selector_sum {n : ℕ} (t : Fin n → Bool → ℤ) :
    ∑ s : Fin n → Bool, ∏ j, t j (s j) = ∏ j, ∑ b, t j b :=
  (Fintype.prod_sum t).symm

/-- Test 2, all addresses: for tags forming the permutation `π`, the product of
the address factors is one exactly when every payload matches. -/
theorem tag_test_two {α : Type*} [DecidableEq α] {n : ℕ} (π : Equiv.Perm (Fin n))
    (x y : Fin n → α) :
    (∏ j, ((1 : ℤ) * 1 + (-1) * (if x (π.symm j) = y j then 0 else 1))) =
      if ∀ i, x i = y (π i) then 1 else 0 := by
  simp_rw [tag_test_two_address]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h i
    simpa using h (π i) (Finset.mem_univ _)
  · intro h j _
    simpa using h (π.symm j)

/-- The gadget of the tag test: `11h + 13 <= 24h` for `h >= 1`. -/
theorem gadget_le (h : ℕ) (hh : 1 ≤ h) : 11 * h + 13 ≤ 24 * h := by
  omega

/-- Theorem 14.10 from the two volume bounds: if a network of volume `V` with
`V <= 3N + 10g + 4` must exceed `B`, then `g > (B - 3N - 4)/10`. -/
theorem gates_of_volume (N g V B : ℝ) (hV : V ≤ 3 * N + 10 * g + 4) (hB : B < V) :
    (B - 3 * N - 4) / 10 < g := by
  have : B - 3 * N - 4 < 10 * g := by linarith
  linarith

end PvsNP
