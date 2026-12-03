module

public import JacobiPositivity.Basic

public section

/-!
# The obstruction at `p = 43` and the two counting errors

* `leg_two_43`, `halfSum_leg_43`: `(2/43) = -1` and Jacobi's sum at `43` is `3`.
* `obstruction_43`: `f43 = leg 43 · sigma43` with `sigma43` constant on the orbits of `x ↦ -x` and
  `x ↦ 2x`, so `f43` is admissible with the same `ε = (2/43)` as the Legendre symbol, and its half sum
  is `-3`. Any argument that uses only the admissibility relations therefore cannot prove that the
  half sum is positive at `p = 43`.
* `zhang_case1_67`, `zhang_case1_163`: the bound of Case 1 of arXiv:2506.02434v7 exceeds the true
  number of quadratic residues in `{1, ..., 4k+1}` at `p = 67` (`k = 8`) and `p = 163` (`k = 20`).
* `zhang_case2_31`: at `p = 31` (`k = 3`, `h = 0`), `7` is a residue and `3` is not, and
  `2·7 = 4k - 2·0 + 2`, so the residue `14` is counted both as the extra residue `2(8h+7)` and as the
  residue of the pair `{3, 14}`.
-/

open Finset

namespace JacobiPositivity

theorem leg_two_43 [Fact (Nat.Prime 43)] : leg 43 2 = -1 := by
  rw [show (2 : ZMod 43) = ((2 : ℕ) : ZMod 43) by norm_num, leg_natCast]; decide

theorem halfSum_leg_43 [Fact (Nat.Prime 43)] : halfSum 43 (leg 43) = 3 := by
  rw [halfSum_leg]; decide

lemma f43_eq [Fact (Nat.Prime 43)] : f43 = fun x => leg 43 x * sigma43 x := by
  funext x; rw [leg_eq_legC_val]; revert x; decide

lemma sigma43_neg : ∀ x, sigma43 (-x) = sigma43 x := by decide
lemma sigma43_two : ∀ x, sigma43 (2 * x) = sigma43 x := by decide
lemma sigma43_sign : ∀ x, sigma43 x = 1 ∨ sigma43 x = -1 := by decide
lemma sigma43_one : sigma43 1 = 1 := by decide
lemma f43_half : halfSum 43 f43 = -3 := by decide

theorem obstruction_43 [Fact (Nat.Prime 43)] :
    (∀ x, sigma43 (-x) = sigma43 x) ∧ (∀ x, sigma43 (2 * x) = sigma43 x) ∧
    (∀ x, f43 x = leg 43 x * sigma43 x) ∧ Admissible 43 (leg 43 2) f43 ∧
    halfSum 43 f43 = -3 := by
  refine ⟨sigma43_neg, sigma43_two, fun x => by rw [f43_eq], ?_, f43_half⟩
  rw [f43_eq]
  exact twist_admissible (by norm_num) sigma43 sigma43_neg sigma43_two sigma43_sign sigma43_one

theorem zhang_case1_67 : 67 = 8 * 8 + 3 ∧ zhangBound 8 = 19 ∧ qrCount 67 (4 * 8 + 1) = 18 := by
  refine ⟨rfl, rfl, by decide⟩

theorem zhang_case1_163 : 163 = 8 * 20 + 3 ∧ zhangBound 20 = 43 ∧ qrCount 163 (4 * 20 + 1) = 42 := by
  refine ⟨rfl, rfl, by decide +kernel⟩

theorem zhang_case2_31 : 31 = 8 * 3 + 7 ∧ IsQR 31 7 ∧ ¬ IsQR 31 3 ∧ 2 * 7 = 4 * 3 - 2 * 0 + 2 ∧
    4 * 1 + 3 ≤ 2 * 3 + 1 := by
  refine ⟨rfl, by decide, by decide, rfl, by decide⟩

end JacobiPositivity
