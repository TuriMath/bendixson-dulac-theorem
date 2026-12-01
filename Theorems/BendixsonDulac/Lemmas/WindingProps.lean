import Theorems.BendixsonDulac.Lemmas.WindingInt
import Theorems.BendixsonDulac.Jordan.Proof.Log

/-!
# Lemma 1, part 2 (issue #3): local constancy, decay at infinity, vanishing off `R`

For a `C¹` loop `γ` with `γ T = γ 0` (always `T > 0`, periodic where stated):
* `windingNumber γ T` is constant on connected subsets of the complement of `range γ`;
* it vanishes far from the curve;
* if `γ` lies in an open simply connected `R`, it vanishes at every `p ∉ R`.
-/

namespace TuriMath.BendixsonDulac

open Set

theorem continuousOn_windingNumber {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) (T : ℝ) :
    ContinuousOn (windingNumber γ T) (range γ)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγc := hγ.continuous
  let f : ((range γ)ᶜ : Set (ℝ × ℝ)) → ℝ → ℝ := fun q t =>
    (((γ t).1 - q.1.1) * (deriv γ t).2 - ((γ t).2 - q.1.2) * (deriv γ t).1) /
      (((γ t).1 - q.1.1) ^ 2 + ((γ t).2 - q.1.2) ^ 2)
  have hn : Continuous fun x : ((range γ)ᶜ : Set (ℝ × ℝ)) × ℝ =>
      ((γ x.2).1 - x.1.1.1) * (deriv γ x.2).2 - ((γ x.2).2 - x.1.1.2) * (deriv γ x.2).1 := by
    fun_prop
  have hd : Continuous fun x : ((range γ)ᶜ : Set (ℝ × ℝ)) × ℝ =>
      ((γ x.2).1 - x.1.1.1) ^ 2 + ((γ x.2).2 - x.1.1.2) ^ 2 := by
    fun_prop
  have hf : Continuous f.uncurry := by
    refine hn.div hd ?_
    rintro ⟨q, t⟩ h
    apply q.2
    refine ⟨t, ?_⟩
    simp only at h
    have h1 : (γ t).1 - q.1.1 = 0 := by
      nlinarith [sq_nonneg ((γ t).1 - q.1.1), sq_nonneg ((γ t).2 - q.1.2)]
    have h2 : (γ t).2 - q.1.2 = 0 := by
      nlinarith [sq_nonneg ((γ t).1 - q.1.1), sq_nonneg ((γ t).2 - q.1.2)]
    exact Prod.ext (by simpa [sub_eq_zero] using h1) (by simpa [sub_eq_zero] using h2)
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 T
  exact (continuous_const.mul this : Continuous fun q => (1 / (2 * Real.pi)) * _)

/-- The winding number is constant on connected subsets of the complement of the curve. -/
theorem windingNumber_eq_of_preconnected {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ}
    (hT : γ T = γ 0) {W : Set (ℝ × ℝ)} (hW : IsPreconnected W) (hWs : W ⊆ (range γ)ᶜ)
    {a b : ℝ × ℝ} (ha : a ∈ W) (hb : b ∈ W) : windingNumber γ T a = windingNumber γ T b := by
  have hc : ContinuousOn (windingNumber γ T) W := (continuousOn_windingNumber hγ T).mono hWs
  have hint : ∀ q ∈ W, ∃ n : ℤ, windingNumber γ T q = n := fun q hq =>
    windingNumber_int hγ hT (hWs hq)
  have key : ∀ {a b}, a ∈ W → b ∈ W → windingNumber γ T a < windingNumber γ T b → False := by
    intro a b ha hb hlt
    obtain ⟨n, hn⟩ := hint a ha
    obtain ⟨m, hm⟩ := hint b hb
    rw [hn, hm] at hlt
    have hnm : n < m := by exact_mod_cast hlt
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (windingNumber γ T a) (windingNumber γ T b) := by
      rw [hn, hm]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      constructor <;> linarith
    obtain ⟨c, hcW, hcv⟩ := hW.intermediate_value ha hb hc hmem
    obtain ⟨k, hk⟩ := hint c hcW
    rw [hk] at hcv
    have h2 : (2 * k : ℝ) = 2 * n + 1 := by linarith
    have h3 : 2 * k = 2 * n + 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy (windingNumber γ T a) (windingNumber γ T b) with h | h | h
  · exact (key ha hb h).elim
  · exact h
  · exact (key hb ha h).elim

/-- The winding number vanishes far from the curve. -/
theorem windingNumber_eq_zero_far {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ} (hT0 : 0 < T)
    (hper : ∀ t, γ (t + T) = γ t) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, M < ‖p‖ → p ∉ range γ ∧ windingNumber γ T p = 0 := by
  have hγc := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hrc : IsCompact (range γ) :=
    Function.Periodic.compact_of_continuous (f := γ) (c := T) hper hT0.ne' hγc
  obtain ⟨B, hB⟩ := hrc.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hdc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT0.le⟩)
  refine ⟨B + 2 * T * C / (2 * Real.pi) + 1, fun p hp => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (γ 0) ⟨0, rfl⟩)
  have hTC : 0 ≤ 2 * T * C / (2 * Real.pi) := by positivity
  have hBp : B < ‖p‖ := by linarith
  have hnot : p ∉ range γ := fun h => by have := hB p h; linarith
  refine ⟨hnot, ?_⟩
  obtain ⟨n, hn⟩ := windingNumber_int hγ (by simpa using hper 0) hnot
  have hlow : ∀ t, ‖p‖ - B ≤ ‖cz γ p t‖ := by
    intro t
    have h1 : ‖p‖ - B ≤ ‖γ t - p‖ := by
      have := norm_sub_le (γ t) (γ t - p)
      rw [sub_sub_cancel] at this
      have h2 := hB (γ t) ⟨t, rfl⟩
      linarith
    refine h1.trans ?_
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    refine max_le ?_ ?_
    · have := Complex.abs_re_le_norm (cz γ p t)
      simpa [cz, Real.norm_eq_abs] using this
    · have := Complex.abs_im_le_norm (cz γ p t)
      simpa [cz, Real.norm_eq_abs] using this
  have hup : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖dz γ t / cz γ p t‖ ≤ 2 * C / (‖p‖ - B) := by
    intro t ht
    have ht' : t ∈ Icc 0 T := by
      rw [uIoc_of_le hT0.le] at ht; exact ⟨ht.1.le, ht.2⟩
    rw [norm_div]
    have hd : ‖dz γ t‖ ≤ 2 * C := by
      have h1 : ‖dz γ t‖ ≤ ‖(deriv γ t).1‖ + ‖(deriv γ t).2‖ := by
        refine (norm_add_le _ _).trans ?_
        simp
      have h2 := hC t ht'
      have h3 : ‖(deriv γ t).1‖ ≤ ‖deriv γ t‖ := norm_fst_le _
      have h4 : ‖(deriv γ t).2‖ ≤ ‖deriv γ t‖ := norm_snd_le _
      linarith
    have hpos : 0 < ‖p‖ - B := by linarith
    exact div_le_div₀ (by positivity) hd hpos (hlow t)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := fun t => dz γ t / cz γ p t) (C := 2 * C / (‖p‖ - B)) hup
  have hpos : 0 < ‖p‖ - B := by linarith
  have him : |(∫ t in (0 : ℝ)..T, dz γ t / cz γ p t).im| ≤ 2 * C / (‖p‖ - B) * T := by
    have h1 := (Complex.abs_im_le_norm _).trans hint
    rwa [sub_zero, abs_of_pos hT0] at h1
  have hw : |windingNumber γ T p| < 1 := by
    rw [windingNumber_eq_im hγ T hnot, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hx : 2 * T * C / (2 * Real.pi) < ‖p‖ - B := by linarith
    have hpi := Real.pi_pos
    have h2 : 1 / (2 * Real.pi) * (2 * C / (‖p‖ - B) * T) < 1 := by
      rw [show 1 / (2 * Real.pi) * (2 * C / (‖p‖ - B) * T) =
        (2 * T * C / (2 * Real.pi)) / (‖p‖ - B) by field_simp]
      rw [div_lt_one hpos]; exact hx
    exact lt_of_le_of_lt (by gcongr) h2
  rw [hn] at hw ⊢
  have h1 : |n| < 1 := by exact_mod_cast hw
  have : n = 0 := by rw [abs_lt] at h1; omega
  simp [this]

/-- **The winding number about a point outside a simply connected region vanishes** for every
`C¹` loop inside the region. -/
theorem windingNumber_eq_zero_of_not_mem {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hS : SimplyConnectedSpace R) {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ}
    (hT : γ T = γ 0) (hmem : ∀ t, γ t ∈ R) {p : ℝ × ℝ} (hp : p ∉ R) :
    windingNumber γ T p = 0 := by
  have := hR.locallyPathConnectedSpace
  have hγc := hγ.continuous
  have hnot : p ∉ range γ := fun ⟨t, ht⟩ => hp (ht ▸ hmem t)
  let a : C(R, ℂ) := ⟨fun q => (((q.1.1 - p.1 : ℝ)) : ℂ) + (((q.1.2 - p.2 : ℝ)) : ℂ) * Complex.I,
    by fun_prop⟩
  have ha0 : ∀ q : R, a q ≠ 0 := by
    intro q h
    apply hp
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [a] at h1 h2
    have : q.1 = p := Prod.ext (by linarith) (by linarith)
    exact this ▸ q.2
  set q0 : R := ⟨γ 0, hmem 0⟩ with hq0
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts a
    (a₀ := q0) (e₀ := Complex.log (a q0)) (Complex.exp_log (ha0 q0)) (fun x => ha0 x)
  have hFe : ∀ q, Complex.exp (F q) = a q := fun q => congrFun hF q
  let Lγ : ℝ → ℂ := fun t => F ⟨γ t, hmem t⟩
  have hLc : Continuous Lγ := F.continuous.comp (hγc.subtype_mk hmem)
  have hcont := continuous_integrand hγ hnot
  set h : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, dz γ s / cz γ p s with hh
  have hhc : Continuous h :=
    intervalIntegral.continuous_primitive (fun u v => hcont.intervalIntegrable (μ := MeasureTheory.volume) u v) 0
  have hexp : ∀ t, Complex.exp (Lγ t) = Complex.exp (Lγ 0 + h t) := by
    intro t
    rw [Complex.exp_add]
    have e1 : Complex.exp (Lγ t) = cz γ p t := hFe _
    have e2 : Complex.exp (Lγ 0) = cz γ p 0 := hFe _
    rw [e1, e2]
    exact cz_eq_exp hγ hnot t
  have key := TuriMath.JordanCurveTheorem.Aux.eq_of_exp_eq (X := ℝ) hLc (continuous_const.add hhc)
    hexp 0 T (by show Lγ 0 = Lγ 0 + h 0; simp [hh])
  have hLT : Lγ T = Lγ 0 := by
    show F ⟨γ T, hmem T⟩ = F ⟨γ 0, hmem 0⟩
    simp only [hT]
  rw [hLT] at key
  have hhT : h T = 0 := by
    have : Lγ 0 + h T = Lγ 0 + 0 := by rw [add_zero]; exact key.symm
    exact add_left_cancel this
  rw [windingNumber_eq_im hγ T hnot]
  simp only [hh] at hhT
  rw [hhT]; simp

end TuriMath.BendixsonDulac
