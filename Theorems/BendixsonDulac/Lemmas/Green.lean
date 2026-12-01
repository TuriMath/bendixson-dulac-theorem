import Theorems.BendixsonDulac.Lemmas.Winding

/-!
# Lemma 3 (issue #5): Green's theorem with winding number for a C¹ closed curve
-/

namespace TuriMath.BendixsonDulac

open MeasureTheory

/-- WORK IN PROGRESS (sorry). Green's theorem for a C¹ `T`-periodic curve `γ`, a 1-form
`P dx + Q dy` that is C¹ on an open `U ⊇ range γ ∪ D`, where the winding number is `ε` on the
bounded open set `D` and `0` off `D ∪ range γ`. -/
theorem green_winding {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : ∀ t, γ (t + T) = γ t)
    (hγ : ContDiff ℝ 1 γ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) (hrange : Set.range γ ⊆ U)
    {D : Set (ℝ × ℝ)} {ε : ℝ} (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hDU : D ⊆ U)
    (hw1 : ∀ p ∈ D, windingNumber γ T p = ε)
    (hw0 : ∀ p, p ∉ D → p ∉ Set.range γ → windingNumber γ T p = 0) :
    IntegrableOn (fun p => fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) D volume ∧
    (∫ t in (0 : ℝ)..T, (P (γ t) * (deriv γ t).1 + Q (γ t) * (deriv γ t).2)) =
      ε * ∫ p in D, (fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) := by
  sorry

end TuriMath.BendixsonDulac
