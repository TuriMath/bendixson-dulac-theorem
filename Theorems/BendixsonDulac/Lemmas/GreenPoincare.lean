import Mathlib

/-!
# Lemma 3, part 3: Poincaré lemma with defect (the cone homotopy `s ↦ s·γ`)
-/

open MeasureTheory Set Real

namespace TuriMath.BendixsonDulac

lemma clm_apply_split (L : ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ) : L u = u.1 * L (1, 0) + u.2 * L (0, 1) := by
  have : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]; simp

lemma integrableOn_uIoc_of_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) : IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc c d) := by
  have h1 : IntegrableOn (Function.uncurry F) (uIcc a b ×ˢ uIcc c d) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  exact h1.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The `1`-form `θ = θA dx + θB dy` integrated over the closed curve `γ` equals the integral of
its curl over the cone `s ↦ s γ`. -/
theorem poincare_formula {θA θB : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 1 θA) (hB : ContDiff ℝ 1 θB)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ} (hper : ∀ t, γ (t + T) = γ t) :
    ∫ t in (0 : ℝ)..T, (θA (γ t) * (deriv γ t).1 + θB (γ t) * (deriv γ t).2) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1,
        s * (fderiv ℝ θB (s • γ t) (1, 0) - fderiv ℝ θA (s • γ t) (0, 1)) *
          ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) := by
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hdγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγc : Continuous γ := hγ.continuous
  have hdA : Continuous (fderiv ℝ θA) := hA.continuous_fderiv one_ne_zero
  have hdB : Continuous (fderiv ℝ θB) := hB.continuous_fderiv one_ne_zero
  have hAc : Continuous θA := hA.continuous
  have hBc : Continuous θB := hB.continuous
  -- the two components of the pulled-back form
  set β : ℝ → ℝ → ℝ := fun s t => s * (θA (s • γ t) * (deriv γ t).1 + θB (s • γ t) * (deriv γ t).2)
    with hβ
  set α : ℝ → ℝ → ℝ := fun s t => θA (s • γ t) * (γ t).1 + θB (s • γ t) * (γ t).2 with hα
  set dsβ : ℝ → ℝ → ℝ := fun s t =>
    (θA (s • γ t) * (deriv γ t).1 + θB (s • γ t) * (deriv γ t).2) +
    s * (fderiv ℝ θA (s • γ t) (γ t) * (deriv γ t).1 +
         fderiv ℝ θB (s • γ t) (γ t) * (deriv γ t).2) with hdsβ
  set dtα : ℝ → ℝ → ℝ := fun s t =>
    (fderiv ℝ θA (s • γ t) (s • deriv γ t) * (γ t).1 + θA (s • γ t) * (deriv γ t).1) +
    (fderiv ℝ θB (s • γ t) (s • deriv γ t) * (γ t).2 + θB (s • γ t) * (deriv γ t).2) with hdtα
  have hsγ : Continuous (fun p : ℝ × ℝ => p.1 • γ p.2) := by fun_prop
  have hdsβc : Continuous (Function.uncurry dsβ) := by
    simp only [hdsβ, Function.uncurry]
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θA (p.1 • γ p.2) (γ p.2)) :=
      (hdA.comp hsγ).clm_apply (hγc.comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θB (p.1 • γ p.2) (γ p.2)) :=
      (hdB.comp hsγ).clm_apply (hγc.comp continuous_snd)
    have h3 := hAc.comp hsγ
    have h4 := hBc.comp hsγ
    have h5 : Continuous (fun p : ℝ × ℝ => deriv γ p.2) := hdγ.comp continuous_snd
    fun_prop
  have hdtαc : Continuous (Function.uncurry dtα) := by
    simp only [hdtα, Function.uncurry]
    have hsd : Continuous (fun p : ℝ × ℝ => p.1 • deriv γ p.2) := by
      have : Continuous (fun p : ℝ × ℝ => deriv γ p.2) := hdγ.comp continuous_snd
      fun_prop
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θA (p.1 • γ p.2) (p.1 • deriv γ p.2)) :=
      (hdA.comp hsγ).clm_apply hsd
    have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θB (p.1 • γ p.2) (p.1 • deriv γ p.2)) :=
      (hdB.comp hsγ).clm_apply hsd
    have h3 := hAc.comp hsγ
    have h4 := hBc.comp hsγ
    have h5 : Continuous (fun p : ℝ × ℝ => deriv γ p.2) := hdγ.comp continuous_snd
    have h6 : Continuous (fun p : ℝ × ℝ => γ p.2) := hγc.comp continuous_snd
    fun_prop
  -- derivative in s
  have hs : ∀ s t, HasDerivAt (fun s => β s t) (dsβ s t) s := by
    intro s t
    have hθ : ∀ θ : ℝ × ℝ → ℝ, ContDiff ℝ 1 θ →
        HasDerivAt (fun s : ℝ => θ (s • γ t)) (fderiv ℝ θ (s • γ t) (γ t)) s := by
      intro θ hθ
      have h1 : HasDerivAt (fun s : ℝ => s • γ t) (γ t) s := by
        simpa using (hasDerivAt_id s).smul_const (γ t)
      exact ((hθ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s h1
    have := (hasDerivAt_id s).mul ((((hθ θA hA).mul_const (deriv γ t).1)).add
      ((hθ θB hB).mul_const (deriv γ t).2))
    convert this using 1
    · funext s; simp [hβ]
    · simp [hdsβ]
  -- derivative in t
  have ht : ∀ s t, HasDerivAt (fun t => α s t) (dtα s t) t := by
    intro s t
    have hθ : ∀ θ : ℝ × ℝ → ℝ, ContDiff ℝ 1 θ →
        HasDerivAt (fun t : ℝ => θ (s • γ t)) (fderiv ℝ θ (s • γ t) (s • deriv γ t)) t := by
      intro θ hθ
      have h1 : HasDerivAt (fun t : ℝ => s • γ t) (s • deriv γ t) t :=
        (hγd t).hasDerivAt.const_smul s
      exact ((hθ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
    have h1 := (hγd t).hasDerivAt.fst
    have h2 := (hγd t).hasDerivAt.snd
    have := (((hθ θA hA).mul h1)).add (((hθ θB hB).mul h2))
    convert this using 1
  -- algebra: dsβ - dtα = s * curl * cross
  have halg : ∀ s t, dsβ s t = dtα s t + s * (fderiv ℝ θB (s • γ t) (1, 0) -
      fderiv ℝ θA (s • γ t) (0, 1)) * ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) := by
    intro s t
    simp only [hdsβ, hdtα]
    rw [clm_apply_split (fderiv ℝ θA (s • γ t)) (γ t), clm_apply_split (fderiv ℝ θB (s • γ t)) (γ t),
      clm_apply_split (fderiv ℝ θA (s • γ t)) (s • deriv γ t),
      clm_apply_split (fderiv ℝ θB (s • γ t)) (s • deriv γ t)]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hcross : Continuous (fun t : ℝ => (γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) := by
    have h1 : Continuous (fun t => (γ t).1) := continuous_fst.comp hγc
    have h2 : Continuous (fun t => (γ t).2) := continuous_snd.comp hγc
    have h3 : Continuous (fun t => (deriv γ t).1) := continuous_fst.comp hdγ
    have h4 : Continuous (fun t => (deriv γ t).2) := continuous_snd.comp hdγ
    fun_prop
  set g : ℝ → ℝ → ℝ := fun s t => s * (fderiv ℝ θB (s • γ t) (1, 0) -
      fderiv ℝ θA (s • γ t) (0, 1)) * ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) with hg
  have hgc : Continuous (Function.uncurry g) := by
    simp only [hg, Function.uncurry]
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θA (p.1 • γ p.2) (0, 1)) :=
      (hdA.comp hsγ).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ θB (p.1 • γ p.2) (1, 0)) :=
      (hdB.comp hsγ).clm_apply continuous_const
    have h3 : Continuous (fun p : ℝ × ℝ => (γ p.2).1 * (deriv γ p.2).2 - (γ p.2).2 * (deriv γ p.2).1) :=
      hcross.comp continuous_snd
    fun_prop
  have hβ1 : ∀ t, β 1 t = θA (γ t) * (deriv γ t).1 + θB (γ t) * (deriv γ t).2 := by
    intro t; simp [hβ]
  have hβ0 : ∀ t, β 0 t = 0 := by intro t; simp [hβ]
  have hαper : ∀ s, α s T = α s 0 := by
    intro s
    have hT : γ T = γ 0 := by simpa using hper 0
    simp [hα, hT]
  have hgdef : ∀ s t, g s t = s * (fderiv ℝ θB (s • γ t) (1, 0) -
      fderiv ℝ θA (s • γ t) (0, 1)) * ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) :=
    fun s t => rfl
  clear_value β α dsβ dtα g
  -- continuity of the inner integrals
  have hcts : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) → ∀ t, Continuous (fun s => F s t) :=
    fun F hF t => hF.comp (by fun_prop : Continuous fun s : ℝ => (s, t))
  have hctt : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) → ∀ s, Continuous (fun t => F s t) :=
    fun F hF s => hF.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
  have hL : ∀ t, θA (γ t) * (deriv γ t).1 + θB (γ t) * (deriv γ t).2 = ∫ s in (0 : ℝ)..1, dsβ s t := by
    intro t
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hs s t)
      ((hcts dsβ hdsβc t).intervalIntegrable 0 1)
    rw [this, hβ1, hβ0, sub_zero]
  have hsplit : ∀ t, ∫ s in (0 : ℝ)..1, dsβ s t =
      (∫ s in (0 : ℝ)..1, dtα s t) + ∫ s in (0 : ℝ)..1, g s t := by
    intro t
    rw [← intervalIntegral.integral_add ((hcts dtα hdtαc t).intervalIntegrable 0 1)
      ((hcts g hgc t).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr (fun s _ => (halg s t).trans (by rw [hgdef]))
  simp_rw [hL, hsplit]
  rw [intervalIntegral.integral_add]
  · -- the exact part vanishes by periodicity
    have hzero : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1, dtα s t = 0 := by
      rw [intervalIntegral_intervalIntegral_swap (F := fun t s => dtα s t)
        (integrableOn_uIoc_of_continuous (F := fun t s => dtα s t) (hdtαc.comp continuous_swap) _ _ _ _)]
      have : ∀ s, ∫ t in (0 : ℝ)..T, dtα s t = 0 := by
        intro s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht s t)
          ((hctt dtα hdtαc s).intervalIntegrable 0 T)]
        rw [hαper s, sub_self]
      simp [this]
    rw [hzero, zero_add]
    simp only [hgdef]
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => dtα s t) (hdtαc.comp continuous_swap) 0 1).intervalIntegrable 0 T
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => g s t) (hgc.comp continuous_swap) 0 1).intervalIntegrable 0 T

/-- Quantitative form: if the curl of `θ` is bounded by `E`, the circulation is bounded by
`E` times the integral of `|γ × γ'|`. -/
theorem poincare_bound {θA θB : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 1 θA) (hB : ContDiff ℝ 1 θB)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ} (hT : 0 ≤ T) (hper : ∀ t, γ (t + T) = γ t)
    {E : ℝ} (hE : ∀ x, |fderiv ℝ θB x (1, 0) - fderiv ℝ θA x (0, 1)| ≤ E) :
    |∫ t in (0 : ℝ)..T, (θA (γ t) * (deriv γ t).1 + θB (γ t) * (deriv γ t).2)| ≤
      E * ∫ t in (0 : ℝ)..T, |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1| := by
  rw [poincare_formula hA hB hγ hper]
  have hdγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγc : Continuous γ := hγ.continuous
  have hcross : Continuous (fun t : ℝ => (γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) := by
    have h1 : Continuous (fun t => (γ t).1) := continuous_fst.comp hγc
    have h2 : Continuous (fun t => (γ t).2) := continuous_snd.comp hγc
    have h3 : Continuous (fun t => (deriv γ t).1) := continuous_fst.comp hdγ
    have h4 : Continuous (fun t => (deriv γ t).2) := continuous_snd.comp hdγ
    fun_prop
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := T) hT
    (f := fun t => ∫ s in (0 : ℝ)..1, s * (fderiv ℝ θB (s • γ t) (1, 0) -
        fderiv ℝ θA (s • γ t) (0, 1)) * ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1))
    (g := fun t => E * |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1|)
    (Filter.Eventually.of_forall fun t _ => ?_)
    (Continuous.intervalIntegrable (μ := volume) (continuous_const.mul hcross.abs) 0 T)
  · simpa using this
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s => s * (fderiv ℝ θB (s • γ t) (1, 0) - fderiv ℝ θA (s • γ t) (0, 1)) *
        ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1))
      (C := E * |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1|) (fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs.1]
        have h0 := abs_nonneg ((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1)
        have h1 := hE (s • γ t)
        have h2 : 0 ≤ |fderiv ℝ θB (s • γ t) (1, 0) - fderiv ℝ θA (s • γ t) (0, 1)| := abs_nonneg _
        calc s * |fderiv ℝ θB (s • γ t) (1, 0) - fderiv ℝ θA (s • γ t) (0, 1)| *
              |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1|
            ≤ 1 * E * |(γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1| := by
              apply mul_le_mul_of_nonneg_right _ h0
              exact mul_le_mul hs.2 h1 h2 zero_le_one
          _ = _ := by ring)
    simpa using this

end TuriMath.BendixsonDulac
