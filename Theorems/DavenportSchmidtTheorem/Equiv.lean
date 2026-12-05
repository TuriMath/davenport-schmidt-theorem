import Theorems.DavenportSchmidtTheorem.A
import Theorems.DavenportSchmidtTheorem.B

/-!
# Davenport–Schmidt: A ↔ B (Euler)

Matching of the two statements: the hypothesis on ξ, the coprimality condition, the height
and the shape of the set of approximants are translated one by one.
-/

namespace TuriMath.DavenportSchmidtTheorem

open Polynomial

/-- Coprimality: A's `gcd (gcd x y) z = 1` is B's "only `1` divides all three". -/
lemma coprime_iff (x y z : ℤ) :
    Int.gcd (Int.gcd x y : ℤ) z = 1 ↔ ∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1 := by
  constructor
  · intro h d hx hy hz
    have h1 : (d : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hx hy)
    have h2 : (d : ℤ) ∣ ((Int.gcd (Int.gcd x y : ℤ) z : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Int.dvd_gcd h1 hz)
    rw [h] at h2
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using h2))
  · intro h
    set g := Int.gcd (Int.gcd x y : ℤ) z with hg
    have h1 : (g : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have hz : (g : ℤ) ∣ z := Int.gcd_dvd_right _ _
    exact h g (h1.trans (Int.gcd_dvd_left _ _)) (h1.trans (Int.gcd_dvd_right _ _)) hz

/-- A degree-2 integer polynomial evaluates as `c₂ α² + c₁ α + c₀`. -/
lemma aeval_deg2 (α : ℝ) (p : ℤ[X]) (hp : p.degree = 2) :
    aeval α p = (p.coeff 2 : ℝ) * α ^ 2 + (p.coeff 1 : ℝ) * α + (p.coeff 0 : ℝ) := by
  have hn : p.natDegree < 3 := by
    have : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hp
    omega
  rw [aeval_eq_sum_range' hn]
  simp [Finset.sum_range_succ]
  ring

/-- A real root of a linear form `y α + z` with `y ≠ 0` is rational. -/
lemma rat_of_linear (α : ℝ) (y z : ℤ) (hy : y ≠ 0) (h : (y : ℝ) * α + z = 0) :
    ¬ Irrational α := by
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  rw [Irrational, not_not]
  refine ⟨(-z : ℚ) / y, ?_⟩
  push_cast
  field_simp
  linarith

/-- A real root of a non-zero triple is rational or quadratic irrational (A's notions). -/
lemma triple_cases (α : ℝ) (x y z : ℤ) (h : A.IsHeightTriple α x y z) :
    ¬ Irrational α ∨ A.IsQuadraticIrrational α := by
  obtain ⟨hne, hpos, -, hroot⟩ := h
  by_cases hirr : Irrational α
  · right
    have hx : x ≠ 0 := by
      rintro rfl
      have hy : y ≠ 0 := by
        rintro rfl
        simp at hroot
        subst hroot
        exact hne ⟨rfl, rfl, rfl⟩
      simp at hroot
      exact rat_of_linear α y z hy hroot hirr
    refine ⟨hirr, C x * X ^ 2 + C y * X + C z, ?_, ?_⟩
    · have : (C x * X ^ 2 + C y * X + C z : ℤ[X]).degree = 2 := by
        compute_degree!
      exact this
    · simp [hroot]
  · left; exact hirr

/-- Hypothesis on ξ: A's "irrational and not quadratic irrational" is B's "no non-zero triple". -/
lemma hyp_iff (ξ : ℝ) :
    (Irrational ξ ∧ ¬ A.IsQuadraticIrrational ξ) ↔
      (∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → (x : ℝ) * ξ ^ 2 + y * ξ + z ≠ 0) := by
  constructor
  · rintro ⟨hirr, hnq⟩ x y z hne hroot
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := by
        rintro rfl
        simp at hroot
        subst hroot
        exact hne ⟨rfl, rfl, rfl⟩
      simp at hroot
      exact rat_of_linear ξ y z hy hroot hirr
    · apply hnq
      refine ⟨hirr, C x * X ^ 2 + C y * X + C z, ?_, ?_⟩
      · have : (C x * X ^ 2 + C y * X + C z : ℤ[X]).degree = 2 := by
          compute_degree!
        exact this
      · simp [hroot]
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      apply h 0 q.den (-q.num) (by simp [q.den_nz])
      rw [← hq]
      have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
      have h2 : (q : ℝ) = q.num / q.den := by simp [Rat.cast_def]
      push_cast
      rw [h2]
      field_simp
      ring
    · rintro ⟨-, p, hp, hroot⟩
      rw [aeval_deg2 ξ p hp] at hroot
      refine h (p.coeff 2) (p.coeff 1) (p.coeff 0) ?_ hroot
      rintro ⟨h2, -, -⟩
      have : p.leadingCoeff = 0 := by
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some hp]; exact h2
      rw [leadingCoeff_eq_zero] at this
      subst this
      simp at hp

/-- The two descriptions of the set of approximants coincide. -/
lemma set_eq (ξ C : ℝ) :
    {α : ℝ | (¬ Irrational α ∨ A.IsQuadraticIrrational α) ∧
        ∃ x y z : ℤ, A.IsHeightTriple α x y z ∧
          |ξ - α| < C * (A.tripleHeight x y z) ^ (-3 : ℤ) * max 1 (ξ ^ 2)} =
    {α : ℝ | ∃ x y z : ℤ, B.IsHeightTriple x y z ∧
      (x : ℝ) * α ^ 2 + y * α + z = 0 ∧
      |ξ - α| < C * ((B.height x y z : ℝ)⁻¹) ^ 3 * max 1 (ξ ^ 2)} := by
  ext α
  simp only [Set.mem_ofPred_eq]
  have hH : ∀ x y z : ℤ, (A.tripleHeight x y z) ^ (-3 : ℤ) = ((B.height x y z : ℝ)⁻¹) ^ 3 := by
    intro x y z
    simp [A.tripleHeight, B.height, zpow_neg, inv_pow]
  constructor
  · rintro ⟨-, x, y, z, ⟨hne, hpos, hcop, hroot⟩, hlt⟩
    exact ⟨x, y, z, ⟨hne, hpos, (coprime_iff x y z).mp hcop⟩, hroot, by rwa [hH] at hlt⟩
  · rintro ⟨x, y, z, ⟨hne, hpos, hcop⟩, hroot, hlt⟩
    have hT : A.IsHeightTriple α x y z := ⟨hne, hpos, (coprime_iff x y z).mpr hcop, hroot⟩
    exact ⟨triple_cases α x y z hT, x, y, z, hT, by rwa [hH]⟩

/-- **A ↔ B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · intro h C hC ξ hξ
    rw [← set_eq]
    exact h ξ ((hyp_iff ξ).mpr hξ).1 ((hyp_iff ξ).mpr hξ).2 C hC
  · intro h ξ hirr hnq C hC
    rw [set_eq]
    exact h C hC ξ ((hyp_iff ξ).mp ⟨hirr, hnq⟩)

end TuriMath.DavenportSchmidtTheorem
