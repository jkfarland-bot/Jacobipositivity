module

public import Mathlib

@[expose] public section

/-!
# Jacobi's positivity: an obstruction to proofs by local relations (statements)

This file is the statement surface for Lean's comparator. It restates, with their exact library
definitions, the objects the results are about, and states each result with `sorry`.
`Solution.lean` proves every statement below with the same name and type, using the development in
`JacobiPositivity/`.

## Definitions

* `halfSum p f = ∑_{x=1}^{(p-1)/2} f(x)`.
* `Admissible p ε f`: `f 0 = 0`, `f x = ±1` for `x ≠ 0`, `f (-x) = -f x`, `f (2x) = ε f x`, `f 1 = 1`.
* `leg p`, the Legendre symbol (Mathlib's quadratic character of `ZMod p`).
* `IsQR p n`, `legC p n`, `qrCount p m`: squares modulo `p` by search.
* `zhangBound k`: the lower bound displayed in Case 1 of arXiv:2506.02434v7.
* `sigma43`, `f43`: a sign on `ZMod 43` constant on the orbits of `x ↦ -x`, `x ↦ 2x`, and `leg 43 · sigma43`.
-/

open Finset

namespace JacobiPositivity


/-- `∑_{x=1}^{(p-1)/2} f(x)`. -/
def halfSum (p : ℕ) (f : ZMod p → ℤ) : ℤ := ∑ x ∈ Icc 1 ((p - 1) / 2), f (x : ZMod p)

/-- The relations used by a proof through the maps `x ↦ -x` and `x ↦ 2x`. -/
structure Admissible (p : ℕ) (ε : ℤ) (f : ZMod p → ℤ) : Prop where
  zero : f 0 = 0
  unit : ∀ x : ZMod p, x ≠ 0 → f x = 1 ∨ f x = -1
  neg : ∀ x : ZMod p, f (-x) = - f x
  two : ∀ x : ZMod p, f (2 * x) = ε * f x
  one : f 1 = 1

/-- The Legendre symbol on `ZMod p`. -/
noncomputable def leg (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ := quadraticChar (ZMod p) x

/-- `n` is congruent to a square modulo `p`. -/
def IsQR (p n : ℕ) : Prop := ∃ y ∈ range p, (y * y) % p = n % p

instance (p n : ℕ) : Decidable (IsQR p n) := by unfold IsQR; infer_instance

/-- The Legendre symbol computed by search. -/
def legC (p n : ℕ) : ℤ := if n % p = 0 then 0 else if IsQR p n then 1 else -1

/-- The number of `1 ≤ n ≤ m` that are squares modulo `p`. -/
def qrCount (p m : ℕ) : ℕ := ((Icc 1 m).filter (fun n => IsQR p n)).card

/-- The bound of Case 1 of arXiv:2506.02434v7 (brackets are integer parts). -/
def zhangBound (k : ℕ) : ℕ :=
  5 + 2 * ((4 * k - 7) / 16) + (4 * k + 2) / 16 + 3 * (k / 4) + 2 * ((2 * k + 1) / 8)

/-- Values of the sign `sigma43` at `0, ..., 42`. -/
def sigma43Table : List ℤ := [1,1,1,1,1,1,1,-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1,-1,1,-1,1,1,1,1,1,1]

/-- Values of `f43` at `0, ..., 42`. -/
def f43Table : List ℤ := [0,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1,1,-1]

/-- A sign on `ZMod 43`, constant on the orbits of `x ↦ -x` and `x ↦ 2x`. -/
def sigma43 (x : ZMod 43) : ℤ := sigma43Table.getD x.val 1

/-- The twisted Legendre symbol at `p = 43`. -/
def f43 (x : ZMod 43) : ℤ := f43Table.getD x.val 0


theorem leg_admissible {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) : Admissible p (leg p 2) (leg p) := by
  sorry

theorem equivariant {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) {f : ZMod p → ℤ}
    (hf : Admissible p (leg p 2) f) :
    ∀ h ∈ Submonoid.closure ({-1, 2} : Set (ZMod p)), ∀ x, f (h * x) = leg p h * f x := by
  sorry

theorem twist_admissible {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) (σ : ZMod p → ℤ)
    (hneg : ∀ x, σ (-x) = σ x) (htwo : ∀ x, σ (2 * x) = σ x)
    (hsign : ∀ x, σ x = 1 ∨ σ x = -1) (hone : σ 1 = 1) :
    Admissible p (leg p 2) (fun x => leg p x * σ x) := by
  sorry

theorem leg_natCast {p : ℕ} [Fact p.Prime] (n : ℕ) : leg p n = legC p n := by
  sorry

theorem leg_two_43 [Fact (Nat.Prime 43)] : leg 43 2 = -1 := by
  sorry

theorem halfSum_leg_43 [Fact (Nat.Prime 43)] : halfSum 43 (leg 43) = 3 := by
  sorry

theorem obstruction_43 [Fact (Nat.Prime 43)] :
    (∀ x, sigma43 (-x) = sigma43 x) ∧ (∀ x, sigma43 (2 * x) = sigma43 x) ∧
    (∀ x, f43 x = leg 43 x * sigma43 x) ∧ Admissible 43 (leg 43 2) f43 ∧
    halfSum 43 f43 = -3 := by
  sorry

theorem zhang_case1_67 : 67 = 8 * 8 + 3 ∧ zhangBound 8 = 19 ∧ qrCount 67 (4 * 8 + 1) = 18 := by
  sorry

theorem zhang_case1_163 : 163 = 8 * 20 + 3 ∧ zhangBound 20 = 43 ∧ qrCount 163 (4 * 20 + 1) = 42 := by
  sorry

theorem zhang_case2_31 : 31 = 8 * 3 + 7 ∧ IsQR 31 7 ∧ ¬ IsQR 31 3 ∧ 2 * 7 = 4 * 3 - 2 * 0 + 2 ∧
    4 * 1 + 3 ≤ 2 * 3 + 1 := by
  sorry

end JacobiPositivity
