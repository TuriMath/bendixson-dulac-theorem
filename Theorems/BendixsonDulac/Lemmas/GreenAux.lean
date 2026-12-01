import Theorems.BendixsonDulac.Lemmas.GreenGlobal

/-!
# Lemma 3, part 7: auxiliary facts (cut-off function, null range, continuity of `w`)
-/

open MeasureTheory Set Real Metric
open scoped Convolution

namespace TuriMath.BendixsonDulac

/-- A smooth cut-off function equal to `1` on a compact set `K` inside an open set `U`,
with compact support inside `U`. -/
lemma exists_cutoff {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ x ∈ K, χ x = 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hφ : φ.rOut = δ / 2 := rfl
  set S : Set (ℝ × ℝ) := cthickening (δ / 2) K with hS
  have hSc : IsCompact S := hK.cthickening
  set g : ℝ × ℝ → ℝ := S.indicator (fun _ => (1 : ℝ)) with hg
  have hgi : Integrable g volume :=
    (integrable_indicator_iff hSc.measurableSet).2 (integrableOn_const hSc.measure_lt_top.ne)
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro hSc fun x hx => ?_
    simp [hg, hx]
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hgi.locallyIntegrable
  · intro x hx
    have h1 := φ.normed_convolution_eq_right (μ := volume) (g := g) (x₀ := x) (fun y hy => by
      have hy' : y ∈ S := by
        rw [hS]
        refine mem_cthickening_of_dist_le y x (δ / 2) K hx ?_
        have := Metric.mem_ball.1 hy
        rw [hφ] at this
        exact this.le
      have hx' : x ∈ S := self_subset_cthickening _ hx
      simp [hg, hy', hx'])
    rw [h1]
    exact indicator_of_mem (self_subset_cthickening _ hx) _
  · exact φ.hasCompactSupport_normed.convolution _ hgc
  · refine (closure_minimal ?_ isClosed_cthickening).trans hKδ
    intro x hx
    have := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (f := φ.normed volume) (g := g) hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 this
    rw [φ.support_normed_eq] at ha
    have hbS : b ∈ S := by
      by_contra hb'
      apply hb
      simp [hg, hb']
    have hda : dist (a + b) b ≤ δ / 2 := by
      have := mem_ball_zero_iff.1 ha
      rw [hφ] at this
      rw [dist_eq_norm, add_sub_cancel_right]
      exact this.le
    have h2 : a + b ∈ cthickening (δ / 2) S := mem_cthickening_of_dist_le _ b _ S hbS hda
    rw [hS, cthickening_cthickening (by positivity) (by positivity)] at h2
    have : δ / 2 + δ / 2 = δ := by ring
    rwa [this] at h2

end TuriMath.BendixsonDulac
