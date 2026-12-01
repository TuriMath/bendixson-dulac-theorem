import Mathlib
import Theorems.BendixsonDulac.A
import Theorems.BendixsonDulac.B

/-!
# Bendixson–Dulac: statements A and B are equivalent (Euler)

The match is structural: `fderiv` along `(1,0)`/`(0,1)` equals the slice `deriv` on the open set `R`
(where `φ f`, `φ g` are C¹); "a.e. on `R`" equals "bad set in `R` is null"; a curve into `ℝ × ℝ`
is a pair of real functions; B's `IsConnected R` follows from `SimplyConnectedSpace R`.
-/

open MeasureTheory

namespace TuriMath.BendixsonDulac

lemma fderiv_fst_eq_deriv (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hd : DifferentiableAt ℝ h p) :
    fderiv ℝ h p (1, 0) = deriv (fun s => h (s, p.2)) p.1 := by
  have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hd' : HasFDerivAt h (fderiv ℝ h p) (p.1, p.2) := by
    simpa using hd.hasFDerivAt
  exact (hd'.comp_hasDerivAt p.1 h1).deriv.symm

lemma fderiv_snd_eq_deriv (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hd : DifferentiableAt ℝ h p) :
    fderiv ℝ h p (0, 1) = deriv (fun s => h (p.1, s)) p.2 := by
  have h1 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hd' : HasFDerivAt h (fderiv ℝ h p) (p.1, p.2) := by
    simpa using hd.hasFDerivAt
  exact (hd'.comp_hasDerivAt p.2 h1).deriv.symm

lemma expr_eq (R : Set (ℝ × ℝ)) (hR : IsOpen R) (f g φ : ℝ × ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R) (hφ : ContDiffOn ℝ 1 φ R)
    (p : ℝ × ℝ) (hp : p ∈ R) :
    A.dulacExpr φ f g p = B.dulacDiv f g φ p := by
  have d1 : DifferentiableAt ℝ (fun q => φ q * f q) p :=
    ((hφ.mul hf).contDiffAt (hR.mem_nhds hp)).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fun q => φ q * g q) p :=
    ((hφ.mul hg).contDiffAt (hR.mem_nhds hp)).differentiableAt (by norm_num)
  unfold A.dulacExpr B.dulacDiv
  rw [fderiv_fst_eq_deriv _ p d1, fderiv_snd_eq_deriv _ p d2]

lemma ae_iff_null (R : Set (ℝ × ℝ)) (hR : IsOpen R) (P : ℝ × ℝ → Prop) :
    (∀ᵐ p ∂(volume.restrict R), P p) ↔ volume {p | p ∈ R ∧ ¬ P p} = 0 := by
  rw [ae_restrict_iff' hR.measurableSet, ae_iff]
  congr! 2
  ext p; simp [not_imp]

lemma set_eq (R : Set (ℝ × ℝ)) (f g φ : ℝ × ℝ → ℝ)
    (e : ∀ p ∈ R, A.dulacExpr φ f g p = B.dulacDiv f g φ p) :
    {p | p ∈ R ∧ ¬ 0 < A.dulacExpr φ f g p} = {p | p ∈ R ∧ B.dulacDiv f g φ p ≤ 0} ∧
    {p | p ∈ R ∧ ¬ A.dulacExpr φ f g p < 0} = {p | p ∈ R ∧ 0 ≤ B.dulacDiv f g φ p} := by
  constructor <;> ext p <;> simp only [Set.mem_setOf_eq, not_lt] <;>
    constructor <;> rintro ⟨hp, h2⟩ <;> refine ⟨hp, ?_⟩ <;> simpa [e p hp] using h2

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA R hR _ hsc f g φ hf hg hφ hsign ⟨x, y, hsol, hper, hnc, hin⟩
    refine hA R hR hsc f g φ hf hg hφ ?_ ⟨fun t => (x t, y t), ?_, ?_, ?_, hin⟩
    · have e : ∀ p ∈ R, A.dulacExpr φ f g p = B.dulacDiv f g φ p := fun p hp =>
        expr_eq R hR f g φ hf hg hφ p hp
      obtain ⟨s1, s2⟩ := set_eq R f g φ e
      rcases hsign with h | h
      · left; rw [ae_iff_null R hR, s1]; exact h
      · right; rw [ae_iff_null R hR, s2]; exact h
    · intro t; exact (hsol t).1.prodMk (hsol t).2
    · obtain ⟨T, hT, h⟩ := hper
      exact ⟨T, hT, fun t => Prod.ext (h t).1 (h t).2⟩
    · exact hnc
  · intro hB R hR hsc f g φ hf hg hφ hsign ⟨γ, hsol, hper, hnc, hin⟩
    have hconn : IsConnected R := by
      haveI : PathConnectedSpace R := inferInstance
      exact (isPathConnected_iff_pathConnectedSpace.mpr this).isConnected
    refine hB R hR hconn hsc f g φ hf hg hφ ?_ ⟨fun t => (γ t).1, fun t => (γ t).2, ?_, ?_, ?_, hin⟩
    · have e : ∀ p ∈ R, A.dulacExpr φ f g p = B.dulacDiv f g φ p := fun p hp =>
        expr_eq R hR f g φ hf hg hφ p hp
      obtain ⟨s1, s2⟩ := set_eq R f g φ e
      rcases hsign with h | h
      · left; rw [ae_iff_null R hR, s1] at h; exact h
      · right; rw [ae_iff_null R hR, s2] at h; exact h
    · intro t
      have := hsol t
      exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t this, (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t this⟩
    · obtain ⟨T, hT, h⟩ := hper
      exact ⟨T, hT, fun t => ⟨by simp only [h t], by simp only [h t]⟩⟩
    · obtain ⟨s, t, h⟩ := hnc
      exact ⟨s, t, h⟩

end TuriMath.BendixsonDulac
