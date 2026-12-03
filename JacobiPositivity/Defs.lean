module

public import Mathlib

@[expose] public section

/-!
# Definitions

* `halfSum p f = ∑_{x=1}^{(p-1)/2} f(x)` for a function `f` on `ZMod p`. For the Legendre symbol and a
  prime `p ≡ 3 (mod 4)` this is Jacobi's sum, which is positive by Dirichlet's class number formula.
* `Admissible p ε f`: `f` vanishes at `0`, takes the values `±1` elsewhere, is odd (`f(-x) = -f(x)`),
  satisfies `f(2x) = ε f(x)` and `f(1) = 1`. With `ε = (2/p)` these are the only properties of the
  Legendre symbol that a proof by the maps `x ↦ -x`, `x ↦ 2x`, `x ↦ (p - x)/2` can use.
* `leg p x`, the Legendre symbol (Mathlib's quadratic character of `ZMod p`).
* `IsQR p n`: `n` is congruent to a square modulo `p`, tested by search; `legC p n`, the Legendre symbol
  computed by that search; `qrCount p m`, the number of `1 ≤ n ≤ m` that are squares modulo `p`.
* `zhangBound k`, the lower bound displayed in Case 1 of arXiv:2506.02434v7 for the number of quadratic
  residues in `{1, ..., 4k+1}` when `p = 8k + 3`.
* `sigma43` and `f43`: a sign that is constant on the orbits of `x ↦ -x` and `x ↦ 2x` in `ZMod 43`, and
  the twisted Legendre symbol `f43 = leg 43 · sigma43`, given by their tables of values.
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

end JacobiPositivity
