import Mathlib

/-!
# Davenport–Schmidt theorem: statement A (Noether)

Source: Wikipedia, "Davenport–Schmidt theorem", after H. Davenport and W. M. Schmidt,
"Approximation to real numbers by quadratic irrationals", Acta Arith. 13 (1967), 169–176, Thm 1.
-/

namespace TuriMath.DavenportSchmidtTheorem.A

open Polynomial

/-- "a quadratic irrational": an irrational real number that is a root of a non-zero integer
polynomial of degree 2. (`degree = 2` already forces the polynomial to be non-zero.) -/
def IsQuadraticIrrational (α : ℝ) : Prop :=
  Irrational α ∧ ∃ p : ℤ[X], p.degree = 2 ∧ aeval α p = 0

/-- "x, y, and z are not all zero, the first non-zero one among them is positive, they are
relatively prime, and xα² + yα + z = 0": the defining property of the triple behind `H(α)`. -/
def IsHeightTriple (α : ℝ) (x y z : ℤ) : Prop :=
  ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
  (0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z)) ∧
  Int.gcd (Int.gcd x y : ℤ) z = 1 ∧
  (x : ℝ) * α ^ 2 + (y : ℝ) * α + (z : ℝ) = 0

/-- `H(α) = max{|x|, |y|, |z|}` for a height triple `(x, y, z)` of `α`, as a real number. -/
def tripleHeight (x y z : ℤ) : ℝ :=
  ((max (max |x| |y|) |z| : ℤ) : ℝ)

/-- **Davenport–Schmidt theorem.** Line-by-line mapping of the source quote:

* "for any real number ξ"                              ↦ `∀ ξ : ℝ`
* "which is neither rational nor a quadratic irrational" ↦ `Irrational ξ ∧ ¬ IsQuadraticIrrational ξ`
* "where C is any real number satisfying C > 160/9"   ↦ `∀ C : ℝ, 160 / 9 < C`
* "we can find infinitely many real numbers α"        ↦ `{α : ℝ | …}.Infinite` (distinct values of α)
* "which are rational or quadratic irrationals"       ↦ `(¬ Irrational α ∨ IsQuadraticIrrational α)`;
  `Irrational α` is Mathlib's `α ∉ Set.range ((↑) : ℚ → ℝ)`, so `¬ Irrational α` is "α rational".
* "unique integers x, y, z … ; H(α) = max{|x|, |y|, |z|}" ↦ `∃ x y z : ℤ, IsHeightTriple α x y z ∧ …`
  with `tripleHeight x y z` in place of `H(α)`. The source asserts the triple exists and is
  unique for every rational or quadratic irrational α, so "the triple" and "some triple" give
  the same `H(α)`; we use `∃` and do not build uniqueness into the statement.
* "|ξ − α| < C H(α)⁻³ max(1, ξ²)"                     ↦
  `|ξ - α| < C * (tripleHeight x y z) ^ (-3 : ℤ) * max 1 (ξ ^ 2)` (strict, as quoted).

Choices: ξ, α, C are real (source says "real number"); x, y, z are `ℤ` ("integers");
"relatively prime" for three integers is `gcd(gcd(x, y), z) = 1` (jointly coprime, not pairwise). -/
def Statement : Prop :=
  ∀ ξ : ℝ, Irrational ξ → ¬ IsQuadraticIrrational ξ →
    ∀ C : ℝ, 160 / 9 < C →
      {α : ℝ | (¬ Irrational α ∨ IsQuadraticIrrational α) ∧
        ∃ x y z : ℤ, IsHeightTriple α x y z ∧
          |ξ - α| < C * (tripleHeight x y z) ^ (-3 : ℤ) * max 1 (ξ ^ 2)}.Infinite

/-! ## Sanity section

The hypotheses of `Statement` (ξ irrational, ξ not a quadratic irrational, C > 160/9) can hold
together: a Liouville number is transcendental, hence not a root of any non-zero integer quadratic. -/

example : ∃ ξ C : ℝ, Irrational ξ ∧ ¬ IsQuadraticIrrational ξ ∧ 160 / 9 < C := by
  refine ⟨liouvilleNumber 2, 18, (liouville_liouvilleNumber le_rfl).irrational, ?_, by norm_num⟩
  rintro ⟨-, p, hdeg, hroot⟩
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  exact (liouville_liouvilleNumber le_rfl).transcendental ⟨p, hp, hroot⟩

/-- The height-triple notion is satisfiable for a rational α: `1/2` has triple `(0, 2, -1)`. -/
example : IsHeightTriple (1 / 2) 0 2 (-1) ∧ tripleHeight 0 2 (-1) = 2 := by
  refine ⟨⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩), by decide, by norm_num⟩, ?_⟩
  simp [tripleHeight]

/-- … and for a quadratic irrational: `√2` has triple `(1, 0, -2)`, and is a quadratic irrational. -/
example : IsQuadraticIrrational (Real.sqrt 2) ∧ IsHeightTriple (Real.sqrt 2) 1 0 (-2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨irrational_sqrt_two, X ^ 2 - C 2, ?_, ?_⟩,
    ⟨by decide, Or.inl (by decide), by decide, ?_⟩⟩
  · compute_degree!
  · simp [h2, map_ofNat]
  · push_cast
    rw [h2]
    ring

end TuriMath.DavenportSchmidtTheorem.A
