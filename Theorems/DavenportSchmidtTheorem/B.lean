import Mathlib

/-!
# Davenport–Schmidt theorem, statement B (Gauss, blind formalizer B)

Source: Wikipedia, "Davenport–Schmidt theorem", citing H. Davenport and W. M. Schmidt,
"Approximation to real numbers by quadratic irrationals", Acta Arith. 13 (1967), 169–176, Thm 1.

This version is deliberately elementary: no polynomials, no `minpoly`, no `Irrational`.
Everything is said with integer triples `(x, y, z)` and the quadratic form `x α² + y α + z`.

## Mapping from the source quote to the Lean

* "integers x, y, and z" → `x y z : ℤ` in `IsHeightTriple`.
* "x, y, and z are not all zero" → `¬ (x = 0 ∧ y = 0 ∧ z = 0)`.
* "the first non-zero one among them is positive" → `0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z)`.
* "they are relatively prime" → every natural `d` dividing all three is `1`.
* "x α² + y α + z = 0" → `(x : ℝ) * α ^ 2 + y * α + z = 0`.
* "a number α which is either rational or a quadratic irrational" → existence of such a triple
  (a real number is rational or a quadratic irrational exactly when it is a root of a non-zero
  integer quadratic-or-lower `x X² + y X + z`).
* "unique integers x, y, z" / "H(α) = max{|x|, |y|, |z|}" → since the normalized coprime triple is
  unique, "α has height H and satisfies P(H)" is the same as "some normalized coprime triple of α
  has `max (max |x| |y|) |z| = H` and P(H)"; so we quantify over the triple directly.
* "for any real number ξ which is neither rational nor a quadratic irrational" → `ξ : ℝ` with
  `x ξ² + y ξ + z ≠ 0` for every integer triple that is not all zero.
* "where C is any real number satisfying C > 160/9" → `∀ C : ℝ, 160 / 9 < C`.
* "infinitely many real numbers α" (distinct values, per the issue notes) → `Set.Infinite` of a set of reals.
* "|ξ − α| < C H(α)⁻³ max(1, ξ²)" → `|ξ - α| < C * ((H : ℝ)⁻¹) ^ 3 * max 1 (ξ ^ 2)`, strict as quoted.
-/

namespace TuriMath.DavenportSchmidtTheorem.B

/-- `(x, y, z)` is the normalized coprime integer triple of the quote: not all zero, first non-zero
entry positive, and relatively prime (the only natural number dividing all three is `1`). -/
def IsHeightTriple (x y z : ℤ) : Prop :=
  ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
  (0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z)) ∧
  (∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1)

/-- The height `max{|x|, |y|, |z|}` of a triple, as an integer. -/
def height (x y z : ℤ) : ℤ := max (max |x| |y|) |z|

/-- **Davenport–Schmidt (1967).** For every real `C > 160/9` and every real `ξ` that is neither
rational nor a quadratic irrational, there are infinitely many reals `α`, each rational or a
quadratic irrational with normalized coprime triple `(x, y, z)` and height `H = max{|x|,|y|,|z|}`,
such that `|ξ - α| < C · H⁻³ · max(1, ξ²)`. -/
def Statement : Prop :=
  ∀ C : ℝ, 160 / 9 < C →
  ∀ ξ : ℝ, (∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → (x : ℝ) * ξ ^ 2 + y * ξ + z ≠ 0) →
    Set.Infinite {α : ℝ | ∃ x y z : ℤ, IsHeightTriple x y z ∧
      (x : ℝ) * α ^ 2 + y * α + z = 0 ∧
      |ξ - α| < C * ((height x y z : ℝ)⁻¹) ^ 3 * max 1 (ξ ^ 2)}

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- `C = 18` satisfies `C > 160/9` (160/9 ≈ 17.78). -/
example : (160 / 9 : ℝ) < 18 := by norm_num

/-- A real `ξ` meeting the hypothesis exists: Liouville's number is transcendental, so it is a root
of no non-zero integer `x X² + y X + z`. -/
example : ∃ ξ : ℝ, ∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) →
    (x : ℝ) * ξ ^ 2 + y * ξ + z ≠ 0 := by
  refine ⟨liouvilleNumber 10, fun x y z hne h => ?_⟩
  have ht : Transcendental ℤ (liouvilleNumber 10) :=
    (liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).transcendental
  apply ht
  refine ⟨Polynomial.C x * Polynomial.X ^ 2 + Polynomial.C y * Polynomial.X + Polynomial.C z,
    ?_, ?_⟩
  · intro hp
    apply hne
    have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 2) hp
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff 1) hp
    have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2 h1 h0
    norm_num at h2 h1 h0
    exact ⟨h2, h1, h0⟩
  · simpa using h

/-! ## Concrete checks -/

/-- Golden ratio `φ = (1 + √5)/2`: triple `(1, -1, -1)` (φ² − φ − 1 = 0), height 1. -/
example : IsHeightTriple 1 (-1) (-1) ∧
    ((1 : ℤ) : ℝ) * ((1 + √5) / 2) ^ 2 + ((-1 : ℤ) : ℝ) * ((1 + √5) / 2) + ((-1 : ℤ) : ℝ) = 0 ∧
    height 1 (-1) (-1) = 1 := by
  refine ⟨⟨by decide, by decide, fun d hd _ _ => ?_⟩, ?_, by decide⟩
  · exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hd))
  · have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith [h5]

/-- Rational `α = 1/2`: triple `(0, 2, -1)` (x = 0 as the quote says), height 2. -/
example : IsHeightTriple 0 2 (-1) ∧
    ((0 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ 2 + ((2 : ℤ) : ℝ) * (1 / 2) + ((-1 : ℤ) : ℝ) = 0 ∧
    height 0 2 (-1) = 2 := by
  refine ⟨⟨by decide, by decide, fun d _ _ hd => ?_⟩, by norm_num, by decide⟩
  have : (d : ℤ) ∣ 1 := by simpa using hd
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using this))

/-- `(2, 0, -4)` is not coprime (d = 2), so it is not the height triple of √2; `(1, 0, -2)` is. -/
example : ¬ IsHeightTriple 2 0 (-4) := fun h => by
  have := h.2.2 2 (by decide) (by decide) (by decide)
  omega

/-- `(-1, 0, 2)` has a negative first entry, so it is not normalized. -/
example : ¬ IsHeightTriple (-1) 0 2 := fun h => by
  rcases h.2.1 with h | h | h <;> omega

/-- The hypothesis on ξ really excludes quadratic irrationals: √2 fails it via `(1, 0, -2)`. -/
example : ¬ (∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) →
    (x : ℝ) * (√2) ^ 2 + y * √2 + z ≠ 0) := fun h =>
  h 1 0 (-2) (by decide) (by simp [Real.sq_sqrt])

/-- ...and rationals: `ξ = 3/5` fails it via `(0, 5, -3)`. -/
example : ¬ (∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) →
    (x : ℝ) * (3 / 5 : ℝ) ^ 2 + y * (3 / 5) + z ≠ 0) := fun h =>
  h 0 5 (-3) (by decide) (by norm_num)

end TuriMath.DavenportSchmidtTheorem.B
