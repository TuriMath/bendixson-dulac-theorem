import Theorems.BendixsonDulac.A
import Theorems.BendixsonDulac.Lemmas.Winding

/-!
# Lemma 2 (issue #4): Jordan interior of a periodic orbit lies in the region
-/

namespace TuriMath.BendixsonDulac

open TuriMath.BendixsonDulac.A

/-- WORK IN PROGRESS (sorry). A nonconstant periodic orbit `γ` in a simply connected open `R`
has a bounded open nonempty interior `D ⊆ R` on which the winding number is `ε = ±1`, and the
winding number vanishes off `D ∪ range γ`. -/
theorem jordan_interior {R : Set (ℝ × ℝ)} (hR : IsOpen R) (hS : SimplyConnectedSpace R)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    {γ : ℝ → ℝ × ℝ} (hγ : IsNonconstPeriodicSolIn f g R γ) :
    ∃ (T : ℝ) (D : Set (ℝ × ℝ)) (ε : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
      IsOpen D ∧ D.Nonempty ∧ Bornology.IsBounded D ∧ D ⊆ R ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ p ∈ D, windingNumber γ T p = ε) ∧
      (∀ p, p ∉ D → p ∉ Set.range γ → windingNumber γ T p = 0) := by
  sorry

end TuriMath.BendixsonDulac
