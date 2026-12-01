import Theorems.BendixsonDulac.Lemmas.GreenKernel
import Theorems.BendixsonDulac.Lemmas.Winding

/-!
# Lemma 3, part 4: Fubini — the circulation of `k ⋆ h` is `∫ w h`
-/

open MeasureTheory Set Real

namespace TuriMath.BendixsonDulac

lemma Vconv_eq_sub (k h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : Vconv k h a = ∫ p, k (a - p) * h p := by
  unfold Vconv
  rw [← integral_sub_left_eq_self (fun z => k z * h (a - z)) volume a]
  simp

lemma exists_support_bound {h : ℝ × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    ∃ R H : ℝ, 0 ≤ H ∧ (∀ p, h p ≠ 0 → ‖p‖ ≤ R) ∧ ∀ p, |h p| ≤ H := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨H, hH⟩ := hh.bounded_above_of_compact_support hc
  refine ⟨R, max H 0, le_max_right _ _, fun p hp => ?_, fun p => (hH p).trans (le_max_left _ _)⟩
  have := hR (subset_tsupport _ hp)
  simpa using this

lemma enorm2_le_sqrt2_norm (z : ℝ × ℝ) : enorm2 z ≤ Real.sqrt 2 * ‖z‖ := by
  apply enorm2_le_of_abs
  · exact (norm_fst_le z)
  · exact (norm_snd_le z)

/-- The integrand of the Fubini swap. -/
noncomputable def Fk (γ : ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  h q.2 * (kerA (γ q.1 - q.2) * (deriv γ q.1).1 + kerB (γ q.1 - q.2) * (deriv γ q.1).2)

lemma measurable_Fk {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (hdγ : Continuous (deriv γ))
    {h : ℝ × ℝ → ℝ} (hh : Continuous h) : Measurable (Fk γ h) := by
  unfold Fk
  have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) => γ q.1 - q.2) :=
    (hγ.measurable.comp measurable_fst).sub measurable_snd
  have h2 : Measurable (fun q : ℝ × (ℝ × ℝ) => deriv γ q.1) := hdγ.measurable.comp measurable_fst
  have h3 : Measurable (fun q : ℝ × (ℝ × ℝ) => h q.2) := hh.measurable.comp measurable_snd
  exact h3.mul (((measurable_kerA.comp h1).mul (measurable_fst.comp h2)).add
    ((measurable_kerB.comp h1).mul (measurable_snd.comp h2)))

lemma integrable_Fk {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (hdγ : Continuous (deriv γ))
    {h : ℝ × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) (T : ℝ) :
    Integrable (Fk γ h) ((volume.restrict (uIoc 0 T)).prod volume) := by
  obtain ⟨R, H, hH0, hR, hHb⟩ := exists_support_bound hh hc
  obtain ⟨M1, hM1⟩ := (isCompact_uIcc : IsCompact (uIcc (0 : ℝ) T)).exists_bound_of_continuousOn
    hγ.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_uIcc : IsCompact (uIcc (0 : ℝ) T)).exists_bound_of_continuousOn
    hdγ.continuousOn
  set M := max M1 M2 with hM
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM1 0 (left_mem_uIcc))
    exact this.trans (le_max_left _ _)
  have hMγ : ∀ t ∈ uIcc 0 T, ‖γ t‖ ≤ M := fun t ht => (hM1 t ht).trans (le_max_left _ _)
  have hMd : ∀ t ∈ uIcc 0 T, ‖deriv γ t‖ ≤ M := fun t ht => (hM2 t ht).trans (le_max_right _ _)
  set ρ := Real.sqrt 2 * (M + R) with hρ
  set g : ℝ × ℝ → ℝ := fun z => if enorm2 z ≤ ρ then (enorm2 z)⁻¹ else 0 with hg
  have hgint : Integrable g volume := integrable_inv_enorm2_indicator ρ
  set C₀ : ℝ := H * (2 * π)⁻¹ * (2 * M) with hC₀
  have hmeas := measurable_Fk hγ hdγ hh
  have hbound : ∀ t ∈ uIcc 0 T, ∀ p, ‖Fk γ h (t, p)‖ ≤ C₀ * g (γ t - p) := by
    intro t ht p
    have hgn : 0 ≤ g (γ t - p) := by
      simp only [hg]; split_ifs
      · exact inv_nonneg.2 (enorm2_nonneg _)
      · exact le_rfl
    have hC0 : 0 ≤ C₀ := mul_nonneg (mul_nonneg hH0 (inv_nonneg.2 (by positivity))) (by linarith)
    by_cases hp : h p = 0
    · simp only [Fk, hp, zero_mul, norm_zero]; exact mul_nonneg hC0 hgn
    have hpR := hR p hp
    have hnorm : ‖γ t - p‖ ≤ M + R := (norm_sub_le _ _).trans (add_le_add (hMγ t ht) hpR)
    have he : enorm2 (γ t - p) ≤ ρ :=
      (enorm2_le_sqrt2_norm _).trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    have hgeq : g (γ t - p) = (enorm2 (γ t - p))⁻¹ := by simp [hg, he]
    rw [hgeq]
    have hz : γ t - p ≠ 0 ∨ γ t - p = 0 := by tauto
    rcases hz with hz | hz
    · have hpos := enorm2_pos hz
      unfold Fk
      simp only
      rw [Real.norm_eq_abs, abs_mul]
      have hd1 : |(deriv γ t).1| ≤ M := (norm_fst_le _).trans (hMd t ht)
      have hd2 : |(deriv γ t).2| ≤ M := (norm_snd_le _).trans (hMd t ht)
      have hk1 := abs_kerA_le (γ t - p)
      have hk2 := abs_kerB_le (γ t - p)
      calc |h p| * |kerA (γ t - p) * (deriv γ t).1 + kerB (γ t - p) * (deriv γ t).2|
          ≤ H * ((2 * π)⁻¹ * (enorm2 (γ t - p))⁻¹ * M + (2 * π)⁻¹ * (enorm2 (γ t - p))⁻¹ * M) := by
            apply mul_le_mul (hHb p) _ (abs_nonneg _) hH0
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul hk1 hd1 (abs_nonneg _) (by positivity)
            · rw [abs_mul]; exact mul_le_mul hk2 hd2 (abs_nonneg _) (by positivity)
        _ = C₀ * (enorm2 (γ t - p))⁻¹ := by simp only [hC₀]; ring
    · have hA0 : kerA (γ t - p) = 0 := by simp [kerA, hz]
      have hB0 : kerB (γ t - p) = 0 := by simp [kerB, hz]
      unfold Fk
      simp only [hA0, hB0, zero_mul, add_zero, mul_zero, norm_zero]
      exact mul_nonneg hC0 (inv_nonneg.2 (enorm2_nonneg _))
  have hgt : ∀ t : ℝ, Integrable (fun p => g (γ t - p)) volume :=
    fun t => hgint.comp_sub_left (γ t)
  have hgi : ∀ t : ℝ, ∫ p, g (γ t - p) = ∫ z, g z :=
    fun t => integral_sub_left_eq_self g volume (γ t)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    refine ((hgt t).const_mul C₀).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (hmeas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable
    · exact hbound t (uIoc_subset_uIcc ht) p
  · refine (integrableOn_const (C := C₀ * ∫ z, g z) (by simp)).mono' ?_ ?_
    · exact (hmeas.norm.aestronglyMeasurable).integral_prod_right'
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
      have h1 : ∫ p, ‖Fk γ h (t, p)‖ ≤ ∫ p, C₀ * g (γ t - p) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => norm_nonneg _)
          ((hgt t).const_mul C₀) (Filter.Eventually.of_forall fun p => hbound t (uIoc_subset_uIcc ht) p)
      rw [integral_const_mul, hgi] at h1
      have h2 : 0 ≤ ∫ p, ‖Fk γ h (t, p)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg h2]
      exact h1

lemma integrable_ker_h {k h : ℝ × ℝ → ℝ} (hk : LocallyIntegrable k volume)
    (hh : Continuous h) (hc : HasCompactSupport h) (a : ℝ × ℝ) :
    Integrable (fun p => k (a - p) * h p) volume := by
  have := hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hh a
  have h2 : Integrable (fun z => k z * h (a - z)) volume := this
  have := h2.comp_sub_left a
  simpa using this

theorem circulation_Vconv {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {h : ℝ × ℝ → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (Vconv kerA h (γ t) * (deriv γ t).1 + Vconv kerB h (γ t) * (deriv γ t).2)) =
      ∫ p, windingNumber γ T p * h p ∧
    Integrable (fun p => windingNumber γ T p * h p) volume := by
  have hγc : Continuous γ := hγ.continuous
  have hdγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hF := integrable_Fk hγc hdγ hh hc T
  have hkA := locallyIntegrable_of_ker measurable_kerA abs_kerA_le
  have hkB := locallyIntegrable_of_ker measurable_kerB abs_kerB_le
  have hswap := intervalIntegral_integral_swap (a := 0) (b := T) (μ := volume)
    (f := fun t p => Fk γ h (t, p)) hF
  -- left side
  have hleft : ∀ t, ∫ p, Fk γ h (t, p) =
      Vconv kerA h (γ t) * (deriv γ t).1 + Vconv kerB h (γ t) * (deriv γ t).2 := by
    intro t
    simp only [Fk, Vconv_eq_sub]
    have e : ∀ p, h p * (kerA (γ t - p) * (deriv γ t).1 + kerB (γ t - p) * (deriv γ t).2) =
        kerA (γ t - p) * h p * (deriv γ t).1 + kerB (γ t - p) * h p * (deriv γ t).2 := by
      intro p; ring
    simp_rw [e]
    rw [integral_add ((integrable_ker_h hkA hh hc (γ t)).mul_const _)
      ((integrable_ker_h hkB hh hc (γ t)).mul_const _), integral_mul_const, integral_mul_const]
  -- right side
  have hright : ∀ p, ∫ t in (0 : ℝ)..T, Fk γ h (t, p) = windingNumber γ T p * h p := by
    intro p
    have pt : ∀ t, Fk γ h (t, p) = (h p * (1 / (2 * π))) *
        ((((γ t).1 - p.1) * (deriv γ t).2 - ((γ t).2 - p.2) * (deriv γ t).1) /
          (((γ t).1 - p.1) ^ 2 + ((γ t).2 - p.2) ^ 2)) := by
      intro t
      simp only [Fk, kerA, kerB, Prod.fst_sub, Prod.snd_sub]
      by_cases hD : ((γ t).1 - p.1) ^ 2 + ((γ t).2 - p.2) ^ 2 = 0
      · simp [hD]
      · have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
    simp_rw [pt]
    rw [intervalIntegral.integral_const_mul]
    unfold windingNumber
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hleft] at hswap
    rw [hswap]
    simp_rw [hright]
  · have h2 := hF.swap
    have h3 := h2.integral_prod_left
    refine h3.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp, Prod.swap_prod_mk]
    rw [← hright p, intervalIntegral.integral_of_le hT, uIoc_of_le hT]

end TuriMath.BendixsonDulac
