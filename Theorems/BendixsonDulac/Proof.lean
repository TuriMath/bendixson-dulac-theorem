import Theorems.BendixsonDulac.A
import Theorems.BendixsonDulac.Lemmas.Jordan
import Theorems.BendixsonDulac.Lemmas.Green

/-!
# Bendixson–Dulac: proof (assembly, issue #6)
-/

open MeasureTheory

namespace TuriMath.BendixsonDulac

open TuriMath.BendixsonDulac.A

/-- The integral of an a.e.-positive function over a nonempty open set is positive. -/
theorem setIntegral_pos_of_ae_pos {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hne : D.Nonempty)
    {h : ℝ × ℝ → ℝ} (hi : IntegrableOn h D volume) (hpos : ∀ᵐ p ∂(volume.restrict D), 0 < h p) :
    0 < ∫ p in D, h p := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun p hp => hp.le) hi]
  have h0 : (volume.restrict D) (Function.support h)ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hpos)
    intro p hp hlt
    exact hp (hlt.ne')
  have hD0 : 0 < (volume.restrict D) Set.univ := by
    rw [Measure.restrict_apply_univ]; exact hD.measure_pos volume hne
  calc 0 < (volume.restrict D) Set.univ := hD0
    _ ≤ (volume.restrict D) (Function.support h) + (volume.restrict D) (Function.support h)ᶜ := by
      calc (volume.restrict D) Set.univ = (volume.restrict D) (Function.support h ∪ (Function.support h)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [h0, add_zero]

theorem main : A.Statement := by
  intro R hR hS f g φ hf hg hφ hsign ⟨γ, hγ⟩
  obtain ⟨T, D, ε, hT, hper, hDo, hDne, hDb, hDR, hε, hw1, hw0⟩ := jordan_interior hR hS hf hg hγ
  obtain ⟨hder, -, -, hmem⟩ := hγ
  have hdiff : Differentiable ℝ γ := fun t => (hder t).differentiableAt
  have hderiv : ∀ t, deriv γ t = (f (γ t), g (γ t)) := fun t => (hder t).deriv
  have hcont : Continuous (deriv γ) := by
    have : deriv γ = fun t => (f (γ t), g (γ t)) := funext hderiv
    rw [this]
    exact ((hf.continuousOn.comp_continuous hdiff.continuous hmem).prodMk
      (hg.continuousOn.comp_continuous hdiff.continuous hmem))
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩
  have hP : ContDiffOn ℝ 1 (fun p => -(φ p * g p)) R := (hφ.mul hg).neg
  have hQ : ContDiffOn ℝ 1 (fun p => φ p * f p) R := hφ.mul hf
  obtain ⟨hint, heq⟩ := green_winding hT hper hγ1 hR hP hQ (Set.range_subset_iff.2 hmem)
    hDo hDb hDR
    (by rcases hε with h | h <;> simp [h]) hw1 hw0
  have hh : ∀ p, fderiv ℝ (fun p => φ p * f p) p (1, 0) -
      fderiv ℝ (fun p => -(φ p * g p)) p (0, 1) = dulacExpr φ f g p := by
    intro p
    rw [dulacExpr, fderiv_fun_neg]
    simp [sub_eq_add_neg]
  simp_rw [hh] at hint heq
  have hz : (∫ t in (0 : ℝ)..T, (-(φ (γ t) * g (γ t)) * (deriv γ t).1 +
      φ (γ t) * f (γ t) * (deriv γ t).2)) = 0 := by
    have : ∀ t, -(φ (γ t) * g (γ t)) * (deriv γ t).1 +
        φ (γ t) * f (γ t) * (deriv γ t).2 = 0 := by
      intro t; rw [hderiv]; ring
    simp only [this, intervalIntegral.integral_zero]
  rw [hz] at heq
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
  have hI : ∫ p in D, dulacExpr φ f g p = 0 := by
    rcases mul_eq_zero.1 heq.symm with h | h
    · exact absurd h hε0
    · exact h
  rcases hsign with hs | hs
  · have := setIntegral_pos_of_ae_pos hDo hDne hint
      (ae_restrict_of_ae_restrict_of_subset hDR hs)
    exact absurd hI this.ne'
  · have : 0 < ∫ p in D, -dulacExpr φ f g p := setIntegral_pos_of_ae_pos (h := fun p => -dulacExpr φ f g p) hDo hDne hint.neg
      (( ae_restrict_of_ae_restrict_of_subset hDR hs).mono fun p hp => by simpa using hp)
    rw [integral_neg] at this
    exact absurd hI (by linarith)

end TuriMath.BendixsonDulac
