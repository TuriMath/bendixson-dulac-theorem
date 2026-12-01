import Theorems.BendixsonDulac.Lemmas.Winding

/-!
# Lemma 1, part 1 (issue #3): the winding number is an integer

For a `C¹` loop `γ` (`γ T = γ 0`) and `p ∉ range γ`, `windingNumber γ T p ∈ ℤ`.
-/

namespace TuriMath.BendixsonDulac

open Complex Set

/-- The point `γ t - p` as a complex number. -/
noncomputable def cz (γ : ℝ → ℝ × ℝ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  (((γ t).1 - p.1 : ℝ) : ℂ) + (((γ t).2 - p.2 : ℝ) : ℂ) * I

/-- The velocity `γ'(t)` as a complex number. -/
noncomputable def dz (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℂ :=
  (((deriv γ t).1 : ℝ) : ℂ) + (((deriv γ t).2 : ℝ) : ℂ) * I

theorem cz_ne_zero {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∉ range γ) (t : ℝ) : cz γ p t ≠ 0 := by
  intro h
  apply hp
  refine ⟨t, ?_⟩
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [cz] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

theorem windingIntegrand_eq (γ : ℝ → ℝ × ℝ) (p : ℝ × ℝ) (t : ℝ) :
    (((γ t).1 - p.1) * (deriv γ t).2 - ((γ t).2 - p.2) * (deriv γ t).1) /
      (((γ t).1 - p.1) ^ 2 + ((γ t).2 - p.2) ^ 2) = (dz γ t / cz γ p t).im := by
  rw [Complex.div_im]
  simp only [dz, cz, Complex.normSq_apply]
  simp
  by_cases h : ((γ t).1 - p.1) ^ 2 + ((γ t).2 - p.2) ^ 2 = 0
  · have h1 : (γ t).1 - p.1 = 0 := by nlinarith [sq_nonneg ((γ t).1 - p.1), sq_nonneg ((γ t).2 - p.2)]
    have h2 : (γ t).2 - p.2 = 0 := by nlinarith [sq_nonneg ((γ t).1 - p.1), sq_nonneg ((γ t).2 - p.2)]
    simp [h1, h2]
  · field_simp

theorem hasDerivAt_cz {γ : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (cz γ p) (dz γ t) t := by
  have h := (hγ t).hasDerivAt
  have h1 : HasDerivAt (fun s => (γ s).1 - p.1) (deriv γ t).1 t := h.fst.sub_const _
  have h2 : HasDerivAt (fun s => (γ s).2 - p.2) (deriv γ t).2 t := h.snd.sub_const _
  exact (h1.ofReal_comp).add (h2.ofReal_comp.mul_const I)

theorem continuous_cz {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (p : ℝ × ℝ) : Continuous (cz γ p) := by
  unfold cz; fun_prop

theorem continuous_dz {γ : ℝ → ℝ × ℝ} (hγ : Continuous (deriv γ)) : Continuous (dz γ) := by
  unfold dz; fun_prop

theorem continuous_integrand {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {p : ℝ × ℝ}
    (hp : p ∉ range γ) : Continuous fun t => dz γ t / cz γ p t :=
  (continuous_dz (hγ.continuous_deriv le_rfl)).div (continuous_cz hγ.continuous p)
    (cz_ne_zero hp)

theorem windingNumber_eq_im {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) (T : ℝ) {p : ℝ × ℝ}
    (hp : p ∉ range γ) :
    windingNumber γ T p = (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..T, dz γ t / cz γ p t).im := by
  unfold windingNumber
  congr 1
  simp_rw [windingIntegrand_eq]
  have := Complex.imCLM.intervalIntegral_comp_comm
    ((continuous_integrand hγ hp).intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  simpa using this

/-- `γ t - p = (γ 0 - p) * exp (∫₀ᵗ γ'/(γ - p))`. -/
theorem cz_eq_exp {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {p : ℝ × ℝ} (hp : p ∉ range γ) (t : ℝ) :
    cz γ p t = cz γ p 0 * Complex.exp (∫ s in (0 : ℝ)..t, dz γ s / cz γ p s) := by
  have hd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hcont := continuous_integrand hγ hp
  set h : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, dz γ s / cz γ p s with hh
  have hh' : ∀ t, HasDerivAt h (dz γ t / cz γ p t) t := fun t =>
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  set g : ℝ → ℂ := fun t => cz γ p t * Complex.exp (-h t) with hg
  have hg' : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 := (hasDerivAt_cz hd p t).mul ((hh' t).neg.cexp)
    convert h1 using 1
    have := cz_ne_zero hp t
    field_simp
    ring
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun t => (hg' t).differentiableAt)
    (fun t => (hg' t).deriv) t 0
  have h0 : h 0 = 0 := by simp [hh]
  simp only [hg, h0, neg_zero, Complex.exp_zero, mul_one] at hconst
  show cz γ p t = cz γ p 0 * Complex.exp (h t)
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

/-- **The winding number of a `C¹` loop about a point off it is an integer.** -/
theorem windingNumber_int {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {T : ℝ} (hT : γ T = γ 0)
    {p : ℝ × ℝ} (hp : p ∉ range γ) : ∃ n : ℤ, windingNumber γ T p = n := by
  have hczT : cz γ p T = cz γ p 0 := by simp [cz, hT]
  have hne := cz_ne_zero hp 0
  have hexp : Complex.exp (∫ s in (0 : ℝ)..T, dz γ s / cz γ p s) = 1 := by
    have := cz_eq_exp hγ hp T
    rw [hczT] at this
    exact (mul_eq_left₀ hne).1 this.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨n, ?_⟩
  rw [windingNumber_eq_im hγ T hp, hn]
  simp
  field_simp

end TuriMath.BendixsonDulac
