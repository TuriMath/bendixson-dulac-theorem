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

/-- The image of a differentiable curve in the plane is Lebesgue-null. -/
lemma volume_range_eq_zero {γ : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ) :
    volume (Set.range γ) = 0 := by
  have hF : DifferentiableOn ℝ (fun q : ℝ × ℝ => γ q.1) univ :=
    (hγ.comp differentiable_fst).differentiableOn
  have hs : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hF.mono (subset_univ _)) hs
  convert this using 2
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨(t, 0), by simp, rfl⟩
  · rintro ⟨q, -, rfl⟩; exact ⟨q.1, rfl⟩

/-- The winding number is continuous off the curve. -/
lemma continuousAt_windingNumber {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) (T : ℝ) {q : ℝ × ℝ}
    (hq : q ∉ Set.range γ) (hrange : IsClosed (Set.range γ)) :
    ContinuousAt (windingNumber γ T) q := by
  have hγc : Continuous γ := hγ.continuous
  have hdγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  set Ω : Set (ℝ × ℝ) := (Set.range γ)ᶜ with hΩ
  have hΩo : IsOpen Ω := hrange.isOpen_compl
  have hcont : Continuous (fun p : Ω => ∫ t in (0 : ℝ)..T,
      ((((γ t).1 - p.1.1) * (deriv γ t).2 - ((γ t).2 - p.1.2) * (deriv γ t).1) /
        (((γ t).1 - p.1.1) ^ 2 + ((γ t).2 - p.1.2) ^ 2))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 T
    have hne : ∀ (p : Ω) (t : ℝ), ((γ t).1 - p.1.1) ^ 2 + ((γ t).2 - p.1.2) ^ 2 ≠ 0 := by
      intro p t h0
      apply p.2
      refine ⟨t, ?_⟩
      have h1 : (γ t).1 - p.1.1 = 0 := by nlinarith [sq_nonneg ((γ t).1 - p.1.1), sq_nonneg ((γ t).2 - p.1.2)]
      have h2 : (γ t).2 - p.1.2 = 0 := by nlinarith [sq_nonneg ((γ t).1 - p.1.1), sq_nonneg ((γ t).2 - p.1.2)]
      exact Prod.ext (by linarith) (by linarith)
    have e1 : Continuous (fun x : Ω × ℝ => (γ x.2).1) := continuous_fst.comp (hγc.comp continuous_snd)
    have e2 : Continuous (fun x : Ω × ℝ => (γ x.2).2) := continuous_snd.comp (hγc.comp continuous_snd)
    have e3 : Continuous (fun x : Ω × ℝ => (deriv γ x.2).1) := continuous_fst.comp (hdγ.comp continuous_snd)
    have e4 : Continuous (fun x : Ω × ℝ => (deriv γ x.2).2) := continuous_snd.comp (hdγ.comp continuous_snd)
    have e5 : Continuous (fun x : Ω × ℝ => x.1.1.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have e6 : Continuous (fun x : Ω × ℝ => x.1.1.2) := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    exact Continuous.div (((e1.sub e5).mul e4).sub ((e2.sub e6).mul e3))
      (((e1.sub e5).pow 2).add ((e2.sub e6).pow 2)) fun x => hne x.1 x.2
  have : ContinuousOn (windingNumber γ T) Ω := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_const.mul hcont
  exact this.continuousAt (hΩo.mem_nhds hq)

end TuriMath.BendixsonDulac
