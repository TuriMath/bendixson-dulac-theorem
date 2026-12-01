import Mathlib

/-!
# Lemma 1 (issue #3): winding number of a C¹ loop about a point

Analytic definition `w(γ,T,p) = (1/2π) ∫₀ᵀ (γ-p) × γ' / |γ-p|² dt`.
-/

namespace TuriMath.BendixsonDulac

/-- Winding number of the loop `γ : [0,T] → ℝ²` about `p`. -/
noncomputable def windingNumber (γ : ℝ → ℝ × ℝ) (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..T,
    (((γ t).1 - p.1) * (deriv γ t).2 - ((γ t).2 - p.2) * (deriv γ t).1) /
      (((γ t).1 - p.1) ^ 2 + ((γ t).2 - p.2) ^ 2)

end TuriMath.BendixsonDulac
