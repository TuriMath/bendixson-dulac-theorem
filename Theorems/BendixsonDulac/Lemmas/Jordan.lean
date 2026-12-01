import Theorems.BendixsonDulac.Lemmas.Green
import Theorems.BendixsonDulac.Lemmas.WindingProps
import Theorems.BendixsonDulac.Lemmas.Orbit
import Theorems.BendixsonDulac.Jordan.Proof

/-!
# Lemma 2 (issue #4): Jordan interior of a periodic orbit lies in the region

For a nonconstant periodic solution `γ` of minimal period `T` in the simply connected open `R`:
the Jordan curve theorem (copied from TuriMath/jordan-curve-theorem, in `Jordan/`) gives the
interior `D` and exterior `V`. The winding number is constant on each, `0` on `V` (it vanishes
far away), and `ε ≠ 0` on `D`: otherwise it would vanish off the curve and Green's theorem
(Lemma 3) applied to the field itself would give `∫ |F(γ)|² = 0`. Since the winding number
vanishes off `R`, `D ⊆ R`.

(Unlike the plan in the issue we do not need `ε = ±1`; Lemma 3 only needs `ε ≠ 0`.)
-/

namespace TuriMath.BendixsonDulac

open Set TuriMath.BendixsonDulac.A

/-- A nonconstant periodic orbit `γ` in a simply connected open `R` has a bounded open nonempty
interior `D ⊆ R` on which the winding number is a constant `ε ≠ 0`, and the winding number
vanishes off `D ∪ range γ`. -/
theorem jordan_interior {R : Set (ℝ × ℝ)} (hR : IsOpen R) (hS : SimplyConnectedSpace R)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    {γ : ℝ → ℝ × ℝ} (hγ : IsNonconstPeriodicSolIn f g R γ) :
    ∃ (T : ℝ) (D : Set (ℝ × ℝ)) (ε : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
      IsOpen D ∧ D.Nonempty ∧ Bornology.IsBounded D ∧ D ⊆ R ∧ ε ≠ 0 ∧
      (∀ p ∈ D, windingNumber γ T p = ε) ∧
      (∀ p, p ∉ D → p ∉ Set.range γ → windingNumber γ T p = 0) := by
  obtain ⟨T, hT, hper, hinj⟩ := exists_minimal_period hR hf hg hγ
  have hγ' := hγ
  obtain ⟨hder, -, ⟨t₁, t₂, hne⟩, hmem⟩ := hγ
  have hdiff : Differentiable ℝ γ := fun t => (hder t).differentiableAt
  have hderiv : ∀ t, deriv γ t = (f (γ t), g (γ t)) := fun t => (hder t).deriv
  have hcont : Continuous (deriv γ) := by
    have : deriv γ = fun t => (f (γ t), g (γ t)) := funext hderiv
    rw [this]
    exact ((hf.continuousOn.comp_continuous hdiff.continuous hmem).prodMk
      (hg.continuousOn.comp_continuous hdiff.continuous hmem))
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩
  have hγT : γ T = γ 0 := by simpa using hper 0
  -- the reparametrised curve of period one
  let γ₁ : ℝ → ℝ × ℝ := fun t => γ (T * t)
  have hrange : range γ₁ = range γ := by
    refine le_antisymm (range_subset_iff.2 fun t => ⟨T * t, rfl⟩) (range_subset_iff.2 fun t => ?_)
    exact ⟨t / T, by simp [γ₁, mul_div_cancel₀ _ hT.ne']⟩
  have hB := TuriMath.JordanCurveTheorem.statementB γ₁ (hdiff.continuous.comp (by fun_prop))
    (fun t => by
      show γ (T * (t + 1)) = γ (T * t)
      rw [mul_add, mul_one]; exact hper _)
    (fun s hs t ht h => by
      have := hinj (T * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ (T * t)
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
      exact mul_left_cancel₀ hT.ne' this)
  obtain ⟨U, V, hUo, hVo, hUc, hVc, -, hUV, -, hUb, hVb, -, -, -⟩ := hB
  rw [hrange] at hUV
  have hUs : U ⊆ (range γ)ᶜ := hUV ▸ subset_union_left
  have hVs : V ⊆ (range γ)ᶜ := hUV ▸ subset_union_right
  -- far away the winding number vanishes; so it vanishes on `V`
  obtain ⟨M, hM⟩ := windingNumber_eq_zero_far hγ1 hT hper
  have hV0 : ∀ v ∈ V, windingNumber γ T v = 0 := by
    have : ∃ v₀ ∈ V, M < ‖v₀‖ := by
      by_contra hcon
      push Not at hcon
      exact hVb ((isBounded_iff_forall_norm_le).2 ⟨M, hcon⟩)
    obtain ⟨v₀, hv₀, hMv⟩ := this
    intro v hv
    rw [← (hM v₀ hMv).2]
    exact windingNumber_eq_of_preconnected hγ1 hγT hVc.isPreconnected hVs hv hv₀
  obtain ⟨u₀, hu₀⟩ := hUc.nonempty
  have hU1 : ∀ u ∈ U, windingNumber γ T u = windingNumber γ T u₀ := fun u hu =>
    windingNumber_eq_of_preconnected hγ1 hγT hUc.isPreconnected hUs hu hu₀
  -- `ε ≠ 0`, by Green's theorem applied to the field itself
  have hε : windingNumber γ T u₀ ≠ 0 := by
    intro h0
    have hw0 : ∀ p, p ∉ (∅ : Set (ℝ × ℝ)) → p ∉ range γ → windingNumber γ T p = 0 := by
      intro p _ hp
      have : p ∈ U ∪ V := hUV.symm ▸ hp
      rcases this with h | h
      · rw [hU1 p h, h0]
      · exact hV0 p h
    obtain ⟨-, hG⟩ := green_winding hT hper hγ1 hR hf hg (range_subset_iff.2 hmem)
      (D := ∅) (ε := 1) isOpen_empty Bornology.isBounded_empty (empty_subset _) one_ne_zero
      (fun p hp => (hp.elim)) hw0
    simp only [MeasureTheory.Measure.restrict_empty, MeasureTheory.integral_zero_measure, mul_zero] at hG
    -- the integrand is `f² + g²` along `γ`, which is positive
    have hzero : ∀ s, ¬ (f (γ s) = 0 ∧ g (γ s) = 0) := by
      intro s hs
      have := const_of_zero hR hf hg hγ' hs
      exact hne ((this t₁).trans (this t₂).symm)
    have hpos : 0 < ∫ t in (0 : ℝ)..T, (f (γ t) * (deriv γ t).1 + g (γ t) * (deriv γ t).2) := by
      have hc : Continuous fun t => f (γ t) * (deriv γ t).1 + g (γ t) * (deriv γ t).2 := by
        have h1 := hf.continuousOn.comp_continuous hdiff.continuous hmem
        have h2 := hg.continuousOn.comp_continuous hdiff.continuous hmem
        have h3 : Continuous fun t => (deriv γ t).1 := continuous_fst.comp hcont
        have h4 : Continuous fun t => (deriv γ t).2 := continuous_snd.comp hcont
        exact (h1.mul h3).add (h2.mul h4)
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 T)
        (fun t _ => ?_) hT
      simp only [hderiv]
      have := hzero t
      by_contra hn
      push Not at hn
      apply this
      constructor <;> nlinarith [sq_nonneg (f (γ t)), sq_nonneg (g (γ t))]
    exact hpos.ne' hG
  have hUR : U ⊆ R := by
    intro u hu
    by_contra hnu
    exact hε ((hU1 u hu).symm.trans (windingNumber_eq_zero_of_not_mem hR hS hγ1 hγT hmem hnu))
  refine ⟨T, U, windingNumber γ T u₀, hT, hper, hUo, ⟨u₀, hu₀⟩, hUb, hUR, hε, hU1, ?_⟩
  intro p hpU hpr
  have : p ∈ U ∪ V := hUV.symm ▸ hpr
  rcases this with h | h
  · exact (hpU h).elim
  · exact hV0 p h

end TuriMath.BendixsonDulac
