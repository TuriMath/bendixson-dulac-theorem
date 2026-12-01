import Mathlib

/-!
# Lemma 3, part 1: polar-coordinate computations for the Biot–Savart kernel
-/

open MeasureTheory Set Real

namespace TuriMath.BendixsonDulac

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def enorm2 (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

lemma enorm2_polar (r θ : ℝ) (hr : 0 ≤ r) : enorm2 (r * Real.cos θ, r * Real.sin θ) = r := by
  unfold enorm2
  have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp only [this]
  exact Real.sqrt_sq hr

lemma enorm2_nonneg (z : ℝ × ℝ) : 0 ≤ enorm2 z := Real.sqrt_nonneg _

lemma enorm2_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < enorm2 z := by
  unfold enorm2
  apply Real.sqrt_pos.2
  by_contra h
  apply hz
  have h1 : z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact Prod.ext (pow_eq_zero_iff (by norm_num) |>.1 h1) (pow_eq_zero_iff (by norm_num) |>.1 h2)

lemma enorm2_sq (z : ℝ × ℝ) : enorm2 z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  unfold enorm2; exact Real.sq_sqrt (by positivity)

lemma continuous_enorm2 : Continuous enorm2 := by unfold enorm2; fun_prop

lemma abs_fst_le_enorm2 (z : ℝ × ℝ) : |z.1| ≤ enorm2 z := by
  unfold enorm2; apply Real.abs_le_sqrt; nlinarith [sq_nonneg z.2]

lemma abs_snd_le_enorm2 (z : ℝ × ℝ) : |z.2| ≤ enorm2 z := by
  unfold enorm2; apply Real.abs_le_sqrt; nlinarith [sq_nonneg z.1]

lemma enorm2_le_of_abs {z : ℝ × ℝ} {c : ℝ} (h1 : |z.1| ≤ c) (h2 : |z.2| ≤ c) :
    enorm2 z ≤ Real.sqrt 2 * c := by
  unfold enorm2
  have hc : 0 ≤ c := (abs_nonneg _).trans h1
  rw [show Real.sqrt 2 * c = Real.sqrt (2 * c ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc]]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]

/-- The inverse-norm function is integrable on Euclidean balls of the plane. -/
lemma integrable_inv_enorm2_indicator (ρ : ℝ) :
    Integrable (fun z : ℝ × ℝ => if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0) volume := by
  have hm : Measurable (fun z : ℝ × ℝ => if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0) := by
    have := continuous_enorm2.measurable
    exact Measurable.ite (measurableSet_le this measurable_const) this.inv measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [← lintegral_comp_polarCoord_symm (fun z => ‖if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0‖ₑ)]
  have hle : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ‖(fun z : ℝ × ℝ => if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0) (polarCoord.symm p)‖ₑ ≤
      (Set.Ioc 0 ρ ×ˢ Set.Ioo (-π) π).indicator (fun _ => (1 : ENNReal)) p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp1 : 0 < p.1 := hp1
    have hpol : enorm2 (polarCoord.symm p) = p.1 := by
      rw [polarCoord_symm_apply]; exact enorm2_polar _ _ hp1.le
    simp only [hpol]
    by_cases h : p.1 ≤ ρ
    · rw [show (if p.1 ≤ ρ then p.1⁻¹ else 0) = p.1⁻¹ from if_pos h, Set.indicator_of_mem (show p ∈ Set.Ioc 0 ρ ×ˢ Set.Ioo (-π) π from ⟨⟨hp1, h⟩, hp2⟩)]
      rw [Real.enorm_eq_ofReal (by positivity), smul_eq_mul, ← ENNReal.ofReal_mul hp1.le,
        mul_inv_cancel₀ hp1.ne']
      simp
    · simp [h]
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        ‖(fun z : ℝ × ℝ => if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0) (polarCoord.symm p)‖ₑ
      ≤ ∫⁻ p in polarCoord.target, (Set.Ioc 0 ρ ×ˢ Set.Ioo (-π) π).indicator (fun _ => (1 : ENNReal)) p :=
        setLIntegral_mono (measurable_const.indicator
          (measurableSet_Ioc.prod measurableSet_Ioo)) hle
    _ ≤ ∫⁻ p, (Set.Ioc 0 ρ ×ˢ Set.Ioo (-π) π).indicator (fun _ => (1 : ENNReal)) p :=
        setLIntegral_le_lintegral _ _
    _ < ⊤ := by
        rw [lintegral_indicator_const (measurableSet_Ioc.prod measurableSet_Ioo)]
        simp [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Radial derivative of a `C¹` compactly supported function, polar integral:
`∫ (z · ∇h(a - z)) / |z|² dz = 2π h(a)`. -/
lemma polar_identity {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (a : ℝ × ℝ) :
    ∫ z : ℝ × ℝ, (z.1 * fderiv ℝ h (a - z) (1, 0) + z.2 * fderiv ℝ h (a - z) (0, 1)) /
      (z.1 ^ 2 + z.2 ^ 2) = 2 * π * h a := by
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ h (a - p.1 • (Real.cos p.2, Real.sin p.2))
    (Real.cos p.2, Real.sin p.2) with hG
  have hstep1 : ∫ z : ℝ × ℝ, (z.1 * fderiv ℝ h (a - z) (1, 0) + z.2 * fderiv ℝ h (a - z) (0, 1)) /
      (z.1 ^ 2 + z.2 ^ 2) = ∫ p in polarCoord.target, G p := by
    rw [← integral_comp_polarCoord_symm]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    simp only [hG, polarCoord_symm_apply, smul_eq_mul]
    have he : (Real.cos p.2, Real.sin p.2) = Real.cos p.2 • ((1 : ℝ), (0 : ℝ)) +
        Real.sin p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hz : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.1 • (Real.cos p.2, Real.sin p.2) := by
      ext <;> simp
    rw [← hz, he, map_add, map_smul, map_smul]
    have hden : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    rw [hden]
    simp only [smul_eq_mul]
    field_simp
  rw [hstep1]
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hfd : HasCompactSupport (fderiv ℝ h) := hc.fderiv ℝ
  have hRh : ∀ z : ℝ × ℝ, R < ‖z‖ → h z = 0 ∧ fderiv ℝ h z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport h := fun hm => by
      have := hR hm; rw [mem_closedBall_zero_iff] at this; linarith
    refine ⟨image_eq_zero_of_notMem_tsupport hz', ?_⟩
    exact image_eq_zero_of_notMem_tsupport (fun hm => hz' (tsupport_fderiv_subset ℝ hm))
  -- the radial bound
  have hfar : ∀ p : ℝ × ℝ, 2 * (|R| + ‖a‖) < p.1 →
      R < ‖a - p.1 • (Real.cos p.2, Real.sin p.2)‖ := by
    intro p hp
    have hr : 0 < p.1 := by
      have : 0 ≤ |R| + ‖a‖ := by positivity
      linarith
    have hnorm : p.1 / 2 ≤ ‖p.1 • (Real.cos p.2, Real.sin p.2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Prod.norm_def]
      have : (1 : ℝ) / 2 ≤ max ‖Real.cos p.2‖ ‖Real.sin p.2‖ := by
        by_contra hlt
        replace hlt := not_le.1 hlt
        have h1 : |Real.cos p.2| < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
        have h2 : |Real.sin p.2| < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
        nlinarith [Real.sin_sq_add_cos_sq p.2, sq_abs (Real.cos p.2), sq_abs (Real.sin p.2),
          abs_nonneg (Real.cos p.2), abs_nonneg (Real.sin p.2)]
      nlinarith
    have h1 := norm_sub_norm_le (p.1 • (Real.cos p.2, Real.sin p.2)) a
    rw [norm_sub_rev] at h1
    have := le_abs_self R
    linarith
  have hbound : ∀ p : ℝ × ℝ, 2 * (|R| + ‖a‖) < p.1 → G p = 0 := by
    intro p hp
    simp only [hG, (hRh _ (hfar p hp)).2]
    simp
  have hGc : Continuous G := by
    have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
    have hz : Continuous (fun p : ℝ × ℝ => a - p.1 • (Real.cos p.2, Real.sin p.2)) := by fun_prop
    have he : Continuous (fun p : ℝ × ℝ => ((Real.cos p.2, Real.sin p.2) : ℝ × ℝ)) := by fun_prop
    exact (hd.comp hz).clm_apply he
  have hint : IntegrableOn G (Set.Ioi 0 ×ˢ Set.Ioo (-π) π) volume := by
    have h1 : IntegrableOn G (Set.Icc 0 (2 * (|R| + ‖a‖)) ×ˢ Set.Icc (-π) π) volume :=
      hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_sdiff_eq_zero h1
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    apply hbound
    by_contra hle
    apply hp.2
    refine ⟨⟨hp.1.1.le, not_lt.1 hle⟩, hp.1.2.1.le, hp.1.2.2.le⟩
  -- inner integral for fixed θ
  have hinner : ∀ θ : ℝ, ∫ r in Set.Ioi (0 : ℝ), G (r, θ) = h a := by
    intro θ
    set φ : ℝ → ℝ := fun r => h (a - r • (Real.cos θ, Real.sin θ)) with hφ
    have hder : ∀ r : ℝ, HasDerivAt φ (-G (r, θ)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => a - r • (Real.cos θ, Real.sin θ))
          (-(Real.cos θ, Real.sin θ)) r := by
        simpa using ((hasDerivAt_id r).smul_const (Real.cos θ, Real.sin θ)).const_sub a
      have h2 : HasFDerivAt h (fderiv ℝ h (a - r • (Real.cos θ, Real.sin θ)))
          (a - r • (Real.cos θ, Real.sin θ)) :=
        ((hh.differentiable one_ne_zero) _).hasFDerivAt
      have := h2.comp_hasDerivAt r h1
      have h3 : HasDerivAt φ ((fderiv ℝ h (a - r • (Real.cos θ, Real.sin θ)))
          (-(Real.cos θ, Real.sin θ))) r := this
      rw [map_neg] at h3
      exact h3
    have hGθ : Continuous (fun r : ℝ => G (r, θ)) := hGc.comp (by fun_prop)
    have hintθ : IntegrableOn (fun r : ℝ => -G (r, θ)) (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun r : ℝ => -G (r, θ)) (Set.Icc 0 (2 * (|R| + ‖a‖))) volume :=
        hGθ.neg.continuousOn.integrableOn_compact isCompact_Icc
      refine IntegrableOn.of_forall_sdiff_eq_zero h1 measurableSet_Ioi ?_
      intro r hr
      have : 2 * (|R| + ‖a‖) < r := by
        by_contra hle; exact hr.2 ⟨hr.1.le, not_lt.1 hle⟩
      simp [hbound (r, θ) this]
    have hlim : Filter.Tendsto φ Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 * (|R| + ‖a‖))] with r hr
      exact (hRh _ (hfar (r, θ) hr)).1.symm
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hintθ hlim
    simp only [integral_neg] at this
    simp only [hφ, zero_smul, sub_zero] at this
    linarith
  have hmeas : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-π) π) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint' : Integrable G ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-π) π))) := by
    rw [← hmeas]; exact hint
  have hfub : ∫ p in polarCoord.target, G p = ∫ θ in Set.Ioo (-π) π, ∫ r in Set.Ioi (0 : ℝ), G (r, θ) := by
    show ∫ p, G p ∂(volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo (-π) π)) = _
    rw [hmeas]
    exact integral_prod_symm G hint'
  rw [hfub]
  simp only [hinner]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  rw [smul_eq_mul]; ring
end TuriMath.BendixsonDulac
