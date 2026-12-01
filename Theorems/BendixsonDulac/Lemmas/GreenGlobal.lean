import Theorems.BendixsonDulac.Lemmas.GreenApprox
import Theorems.BendixsonDulac.Lemmas.GreenPoincare

/-!
# Lemma 3, part 6: Green's theorem with winding number on the whole plane
-/

open MeasureTheory Set Real
open scoped Convolution

namespace TuriMath.BendixsonDulac

/-- The curl `∂Q/∂x - ∂P/∂y`. -/
noncomputable def curl2 (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)

lemma continuous_curl2 {P Q : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    Continuous (curl2 P Q) := by
  unfold curl2
  have h1 := hQ.continuous_fderiv one_ne_zero
  have h2 := hP.continuous_fderiv one_ne_zero
  exact (h1.clm_apply continuous_const).sub (h2.clm_apply continuous_const)

/-- Green's theorem with winding number, global version. -/
theorem green_global {P Q : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hcs : HasCompactSupport (curl2 P Q)) {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ}
    (hT : 0 ≤ T) (hper : ∀ t, γ (t + T) = γ t) :
    (∫ t in (0 : ℝ)..T, (P (γ t) * (deriv γ t).1 + Q (γ t) * (deriv γ t).2)) =
      ∫ p, windingNumber γ T p * curl2 P Q p ∧
    Integrable (fun p => windingNumber γ T p * curl2 P Q p) volume := by
  have hh := continuous_curl2 hP hQ
  have hγc : Continuous γ := hγ.continuous
  have hdγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  refine ⟨?_, (circulation_Vconv hγ hh hcs hT).2⟩
  obtain ⟨R, hRap⟩ := exists_approx hh hcs
  -- a bump function `χ ≥ 1` on the ball of radius `R`
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hχ1 : ∀ p : ℝ × ℝ, ‖p‖ ≤ R → φ p = 1 := fun p hp =>
    φ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hp.trans ((le_abs_self R).trans (by show |R| ≤ |R| + 1; linarith)))
  have hχc : Continuous (φ : ℝ × ℝ → ℝ) := φ.continuous
  have hχs : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hK := (circulation_Vconv hγ hχc hχs hT).2
  set K₀ : ℝ := ∫ p, ‖windingNumber γ T p * φ p‖ with hK₀
  set A : ℝ := ∫ t in (0 : ℝ)..T, |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1| with hA
  set I : ℝ := ∫ t in (0 : ℝ)..T, (P (γ t) * (deriv γ t).1 + Q (γ t) * (deriv γ t).2) with hI
  set J : ℝ := ∫ p, windingNumber γ T p * curl2 P Q p with hJ
  have key : ∀ ε > 0, |I - J| ≤ ε * (A + K₀) := by
    intro ε hε
    obtain ⟨h', hh'1, hh'c, hh'R, hh'ε⟩ := hRap ε hε
    have hh'cont : Continuous h' := hh'1.continuous
    set θA : ℝ × ℝ → ℝ := fun p => P p - Vconv kerA h' p with hθA
    set θB : ℝ × ℝ → ℝ := fun p => Q p - Vconv kerB h' p with hθB
    have hkA := locallyIntegrable_of_ker measurable_kerA abs_kerA_le
    have hkB := locallyIntegrable_of_ker measurable_kerB abs_kerB_le
    have hVA : ContDiff ℝ 1 (Vconv kerA h') := by
      rw [Vconv_eq]
      exact hh'c.contDiff_convolution_right _ hkA hh'1
    have hVB : ContDiff ℝ 1 (Vconv kerB h') := by
      rw [Vconv_eq]
      exact hh'c.contDiff_convolution_right _ hkB hh'1
    have hθAc : ContDiff ℝ 1 θA := hP.sub hVA
    have hθBc : ContDiff ℝ 1 θB := hQ.sub hVB
    have hcurl : ∀ x, fderiv ℝ θB x (1, 0) - fderiv ℝ θA x (0, 1) = curl2 P Q x - h' x := by
      intro x
      obtain ⟨DA, DB, hDA, hDB, hD⟩ := curl_Vconv hh'1 hh'c x
      have e1 : fderiv ℝ θB x = fderiv ℝ Q x - DB := by
        exact (((hQ.differentiable one_ne_zero x).hasFDerivAt).sub hDB).fderiv
      have e2 : fderiv ℝ θA x = fderiv ℝ P x - DA := by
        exact (((hP.differentiable one_ne_zero x).hasFDerivAt).sub hDA).fderiv
      rw [e1, e2]
      simp only [ContinuousLinearMap.sub_apply, curl2]
      linarith
    have hbound := poincare_bound hθAc hθBc hγ hT hper (E := ε) (fun x => by
      rw [hcurl x]
      have h1 := hh'ε x
      have : curl2 P Q x - h' x = -(h' x - curl2 P Q x) := by ring
      rw [this, abs_neg]
      exact h1)
    -- circulation of θ
    have hcircθ : ∫ t in (0 : ℝ)..T, (θA (γ t) * (deriv γ t).1 + θB (γ t) * (deriv γ t).2) =
        I - ∫ p, windingNumber γ T p * h' p := by
      rw [← (circulation_Vconv hγ hh'cont hh'c hT).1]
      simp only [hθA, hθB, hI]
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        beta_reduce; ring
      · apply Continuous.intervalIntegrable
        have := hP.continuous.comp hγc
        have := hQ.continuous.comp hγc
        fun_prop
      · apply Continuous.intervalIntegrable
        have h1 := hVA.continuous.comp hγc
        have h2 := hVB.continuous.comp hγc
        have h3 := continuous_fst.comp hdγ
        have h4 := continuous_snd.comp hdγ
        fun_prop
    rw [hcircθ] at hbound
    -- compare ∫ w h' with ∫ w h
    have hw1 := (circulation_Vconv hγ hh'cont hh'c hT).2
    have hcmp : |(∫ p, windingNumber γ T p * h' p) - J| ≤ ε * K₀ := by
      rw [hJ, ← integral_sub hw1 (circulation_Vconv hγ hh hcs hT).2]
      refine (abs_integral_le_integral_abs).trans ?_
      have hint2 := (circulation_Vconv hγ hh hcs hT).2
      have hrhs : ε * K₀ = ∫ p, ε * ‖windingNumber γ T p * φ p‖ := by
        rw [integral_const_mul]
      rw [hrhs]
      refine integral_mono ((hw1.sub hint2).abs) (hK.norm.const_mul ε) fun p => ?_
      simp only
      have hφ0 : 0 ≤ φ p := φ.nonneg
      have : windingNumber γ T p * h' p - windingNumber γ T p * curl2 P Q p =
          windingNumber γ T p * (h' p - curl2 P Q p) := by ring
      rw [this, abs_mul, norm_mul, Real.norm_eq_abs (φ p), abs_of_nonneg hφ0]
      have hw := abs_nonneg (windingNumber γ T p)
      by_cases hp : ‖p‖ ≤ R
      · rw [hχ1 p hp, mul_one]
        have := hh'ε p
        have hn : ‖windingNumber γ T p‖ = |windingNumber γ T p| := Real.norm_eq_abs _
        rw [hn]
        nlinarith
      · have h0 := hh'R p (not_le.1 hp)
        rw [h0.1, h0.2]
        simp only [sub_self, abs_zero, mul_zero]
        positivity
    calc |I - J| = |(I - ∫ p, windingNumber γ T p * h' p) + ((∫ p, windingNumber γ T p * h' p) - J)| := by
          ring_nf
      _ ≤ |I - ∫ p, windingNumber γ T p * h' p| + |(∫ p, windingNumber γ T p * h' p) - J| := abs_add_le _ _
      _ ≤ ε * A + ε * K₀ := add_le_add hbound hcmp
      _ = ε * (A + K₀) := by ring
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hT fun _ _ => abs_nonneg _
  have hK0 : 0 ≤ K₀ := integral_nonneg fun _ => norm_nonneg _
  by_contra hne
  have hpos : 0 < |I - J| := abs_pos.2 (sub_ne_zero.2 hne)
  have := key (|I - J| / (2 * (A + K₀ + 1))) (by positivity)
  have h2 : |I - J| / (2 * (A + K₀ + 1)) * (A + K₀) < |I - J| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end TuriMath.BendixsonDulac
