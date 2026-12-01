import Theorems.BendixsonDulac.Lemmas.GreenFubini

/-!
# Lemma 3, part 5: uniform `C¹` approximation of a compactly supported continuous function
-/

open MeasureTheory Set Real
open scoped Convolution

namespace TuriMath.BendixsonDulac

lemma exists_approx {h : ℝ × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    ∃ R : ℝ, ∀ ε > 0, ∃ h' : ℝ × ℝ → ℝ, ContDiff ℝ 1 h' ∧ HasCompactSupport h' ∧
      (∀ p, R < ‖p‖ → h p = 0 ∧ h' p = 0) ∧ ∀ p, |h' p - h p| ≤ ε := by
  obtain ⟨R₀, H, -, hR₀, -⟩ := exists_support_bound hh hc
  refine ⟨R₀ + 1, fun ε hε => ?_⟩
  have huc := hc.uniformContinuous_of_continuous hh
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  let φ : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨min δ 1 / 2, min δ 1, by positivity, by
      have : 0 < min δ 1 := lt_min hδ one_pos
      linarith⟩
  have hrOut : φ.rOut = min δ 1 := rfl
  refine ⟨(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h), ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hh.locallyIntegrable)
  · exact φ.hasCompactSupport_normed.convolution _ hc
  · intro p hp
    refine ⟨?_, ?_⟩
    · by_contra hne
      have := hR₀ p hne
      linarith
    by_contra hne
    have := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (f := φ.normed volume) (g := h) hne
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.1 this
    rw [φ.support_normed_eq] at hx
    have hx' : ‖x‖ < 1 := by
      have := mem_ball_zero_iff.1 hx
      exact this.trans_le (by rw [hrOut]; exact min_le_right _ _)
    have hy' := hR₀ y hy
    have : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    linarith
  · intro p
    have := φ.dist_normed_convolution_le (μ := volume) (g := h) (x₀ := p) (ε := ε)
      hh.aestronglyMeasurable (fun x hx => by
        have h1 : dist x p < δ := by
          have := Metric.mem_ball.1 hx
          exact this.trans_le (by rw [hrOut]; exact min_le_left _ _)
        exact (hδε h1).le)
    rw [Real.dist_eq] at this
    exact this

end TuriMath.BendixsonDulac
