import Theorems.BendixsonDulac.Lemmas.GreenPolar

/-!
# Lemma 3, part 2: the Biot–Savart potential `V = k ⋆ h` and its curl
-/

open MeasureTheory Set Real MeasureTheory.Measure
open scoped Convolution

namespace TuriMath.BendixsonDulac

/-- First component of the Biot–Savart kernel `(-z₂, z₁) / (2π |z|²)`. -/
noncomputable def kerA (z : ℝ × ℝ) : ℝ := -z.2 / (2 * π * (z.1 ^ 2 + z.2 ^ 2))
/-- Second component of the Biot–Savart kernel. -/
noncomputable def kerB (z : ℝ × ℝ) : ℝ := z.1 / (2 * π * (z.1 ^ 2 + z.2 ^ 2))

lemma abs_kerA_le (z : ℝ × ℝ) : |kerA z| ≤ (2 * π)⁻¹ * (enorm2 z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [kerA]; have := enorm2_nonneg 0; positivity
  have hp : 0 < enorm2 z := enorm2_pos hz
  have hsq := enorm2_sq z
  unfold kerA
  rw [← hsq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * enorm2 z ^ 2)]
  have := abs_snd_le_enorm2 z
  rw [div_le_iff₀ (by positivity)]
  have h2 : (2 * π)⁻¹ * (enorm2 z)⁻¹ * (2 * π * enorm2 z ^ 2) = enorm2 z := by
    field_simp
  rw [h2]; exact this

lemma abs_kerB_le (z : ℝ × ℝ) : |kerB z| ≤ (2 * π)⁻¹ * (enorm2 z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [kerB]; have := enorm2_nonneg 0; positivity
  have hp : 0 < enorm2 z := enorm2_pos hz
  have hsq := enorm2_sq z
  unfold kerB
  rw [← hsq, abs_div, abs_of_pos (by positivity : 0 < 2 * π * enorm2 z ^ 2)]
  have := abs_fst_le_enorm2 z
  rw [div_le_iff₀ (by positivity)]
  have h2 : (2 * π)⁻¹ * (enorm2 z)⁻¹ * (2 * π * enorm2 z ^ 2) = enorm2 z := by
    field_simp
  rw [h2]; exact this

lemma measurable_kerA : Measurable kerA := by unfold kerA; fun_prop
lemma measurable_kerB : Measurable kerB := by unfold kerB; fun_prop

lemma integrable_ker_indicator {k : ℝ × ℝ → ℝ} (hk : Measurable k)
    (hb : ∀ z, |k z| ≤ (2 * π)⁻¹ * (enorm2 z)⁻¹) (ρ : ℝ) :
    Integrable (fun z => if enorm2 z ≤ ρ then k z else 0) volume := by
  have hm : Measurable (fun z => if enorm2 z ≤ ρ then k z else 0) :=
    Measurable.ite (measurableSet_le continuous_enorm2.measurable measurable_const) hk
      measurable_const
  refine ((integrable_inv_enorm2_indicator ρ).const_mul (2 * π)⁻¹).mono' hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases h : enorm2 z ≤ ρ
  · simp only [h, if_true, Real.norm_eq_abs]; exact hb z
  · simp [h]

lemma locallyIntegrable_of_ker {k : ℝ × ℝ → ℝ} (hk : Measurable k)
    (hb : ∀ z, |k z| ≤ (2 * π)⁻¹ * (enorm2 z)⁻¹) : LocallyIntegrable k volume := by
  intro x
  refine ⟨{z | enorm2 z < enorm2 x + 1}, ?_, ?_⟩
  · exact (isOpen_lt continuous_enorm2 continuous_const).mem_nhds (by simp)
  · have := integrable_ker_indicator hk hb (enorm2 x + 1)
    exact this.integrableOn.congr_fun (fun z hz => by
      have : enorm2 z ≤ enorm2 x + 1 := le_of_lt hz
      simp [this])
      (isOpen_lt continuous_enorm2 continuous_const).measurableSet

/-- The convolution `(k ⋆ h)(a) = ∫ k(z) h(a - z) dz`. -/
noncomputable def Vconv (k h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ := ∫ z, k z * h (a - z)

lemma Vconv_eq (k h : ℝ × ℝ → ℝ) :
    Vconv k h = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h := by
  funext a; simp [Vconv, convolution_def]

lemma hasFDerivAt_Vconv {k h : ℝ × ℝ → ℝ} (hk : LocallyIntegrable k volume)
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (a : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (Vconv k h) D a ∧
      ∀ u, D u = ∫ z, k z * (fderiv ℝ h (a - z) u) := by
  have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hh a
  refine ⟨_, by rw [Vconv_eq]; exact h1, fun u => ?_⟩
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hk (hc.fderiv ℝ)
    (hh.continuous_fderiv one_ne_zero)]
  simp [convolution_def]

lemma integrable_ker_mul_fderiv {k h : ℝ × ℝ → ℝ} (hk : LocallyIntegrable k volume)
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (a u : ℝ × ℝ) :
    Integrable (fun z => k z * (fderiv ℝ h (a - z) u)) volume := by
  have hg : HasCompactSupport (fun w => fderiv ℝ h w u) :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ => L u) (by simp)
  have hgc : Continuous (fun w => fderiv ℝ h w u) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have := hg.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hgc a
  exact this

/-- The curl of the Biot–Savart potential of `h` is `h`. -/
lemma curl_Vconv {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (a : ℝ × ℝ) :
    ∃ DA DB : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (Vconv kerA h) DA a ∧ HasFDerivAt (Vconv kerB h) DB a ∧
      DB (1, 0) - DA (0, 1) = h a := by
  have hkA := locallyIntegrable_of_ker measurable_kerA abs_kerA_le
  have hkB := locallyIntegrable_of_ker measurable_kerB abs_kerB_le
  obtain ⟨DA, hDA, hDA'⟩ := hasFDerivAt_Vconv hkA hh hc a
  obtain ⟨DB, hDB, hDB'⟩ := hasFDerivAt_Vconv hkB hh hc a
  refine ⟨DA, DB, hDA, hDB, ?_⟩
  rw [hDB', hDA', ← integral_sub (integrable_ker_mul_fderiv hkB hh hc a _)
    (integrable_ker_mul_fderiv hkA hh hc a _)]
  have : ∀ z : ℝ × ℝ, kerB z * fderiv ℝ h (a - z) (1, 0) - kerA z * fderiv ℝ h (a - z) (0, 1) =
      (2 * π)⁻¹ * ((z.1 * fderiv ℝ h (a - z) (1, 0) + z.2 * fderiv ℝ h (a - z) (0, 1)) /
        (z.1 ^ 2 + z.2 ^ 2)) := by
    intro z
    unfold kerA kerB
    by_cases hz : z.1 ^ 2 + z.2 ^ 2 = 0
    · simp [hz]
    · field_simp
      ring
  simp_rw [this]
  rw [integral_const_mul, polar_identity hh hc a]
  field_simp

end TuriMath.BendixsonDulac
