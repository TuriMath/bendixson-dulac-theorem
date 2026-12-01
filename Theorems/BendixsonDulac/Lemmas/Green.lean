import Theorems.BendixsonDulac.Lemmas.GreenAux

/-!
# Lemma 3 (issue #5): Green's theorem with winding number for a C¹ closed curve

Proof route (analytic, no polygons): for `h = curl ω` compactly supported, the Biot–Savart potential
`V = k ⋆ h` satisfies `curl V = h` (polar coordinates), `∮_γ V = ∫ w h` (Fubini, the definition of the
winding number `w`), and `ω - V` is almost closed so its circulation is small (Poincaré lemma with
defect); approximate `h` uniformly by `C¹` functions.
-/

namespace TuriMath.BendixsonDulac

open MeasureTheory Set

/-- Multiplying a `C¹`-on-`U` function by a cut-off supported inside `U` gives a global `C¹` function. -/
lemma contDiff_cutoff_mul {χ P : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 1 χ) (hts : tsupport χ ⊆ U) (hP : ContDiffOn ℝ 1 P U) :
    ContDiff ℝ 1 (fun p => χ p * P p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hP.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hts h)
    have := notMem_tsupport_iff_eventuallyEq.1 hx'
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [this] with y hy
    simp [hy]

/-- **Green's theorem with winding number.** -/
theorem green_winding {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : ∀ t, γ (t + T) = γ t)
    (hγ : ContDiff ℝ 1 γ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) (hrange : Set.range γ ⊆ U)
    {D : Set (ℝ × ℝ)} {ε : ℝ} (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hDU : D ⊆ U)
    (hε : ε ≠ 0)
    (hw1 : ∀ p ∈ D, windingNumber γ T p = ε)
    (hw0 : ∀ p, p ∉ D → p ∉ Set.range γ → windingNumber γ T p = 0) :
    IntegrableOn (fun p => fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) D volume ∧
    (∫ t in (0 : ℝ)..T, (P (γ t) * (deriv γ t).1 + Q (γ t) * (deriv γ t).2)) =
      ε * ∫ p in D, (fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) := by
  have hγc : Continuous γ := hγ.continuous
  have hrc : IsCompact (Set.range γ) :=
    Function.Periodic.compact_of_continuous (f := γ) (c := T) hper hT.ne' hγc
  have hrcl : IsClosed (Set.range γ) := hrc.isClosed
  -- the closure of `D` lies in `D ∪ range γ`
  have hcl : closure D ⊆ D ∪ Set.range γ := by
    intro q hq
    by_contra hnot
    have hqD : q ∉ D := fun h => hnot (Or.inl h)
    have hqr : q ∉ Set.range γ := fun h => hnot (Or.inr h)
    have hcont := continuousAt_windingNumber hγ T hqr hrcl
    have h1 := mem_closure_image hcont hq
    have h2 : windingNumber γ T '' D ⊆ {ε} := by
      rintro _ ⟨p, hp, rfl⟩; exact hw1 p hp
    have h3 : windingNumber γ T q ∈ closure {ε} := closure_mono h2 h1
    rw [closure_singleton] at h3
    have h4 := hw0 q hqD hqr
    rw [h4] at h3
    exact hε (Set.mem_singleton_iff.1 h3).symm
  set K : Set (ℝ × ℝ) := closure D ∪ Set.range γ with hK
  have hKc : IsCompact K := hDb.isCompact_closure.union hrc
  have hKU : K ⊆ U := by
    intro x hx
    rcases hx with hx | hx
    · rcases hcl hx with h | h
      · exact hDU h
      · exact hrange h
    · exact hrange hx
  obtain ⟨χ, hχ, hχ1, hχc, hχU⟩ := exists_cutoff hKc hU hKU
  set P' : ℝ × ℝ → ℝ := fun p => χ p * P p with hP'
  set Q' : ℝ × ℝ → ℝ := fun p => χ p * Q p with hQ'
  have hP'c : ContDiff ℝ 1 P' := contDiff_cutoff_mul hU hχ hχU hP
  have hQ'c : ContDiff ℝ 1 Q' := contDiff_cutoff_mul hU hχ hχU hQ
  have hcs : HasCompactSupport (curl2 P' Q') := by
    refine HasCompactSupport.intro hχc.isCompact fun x hx => ?_
    have := notMem_tsupport_iff_eventuallyEq.1 hx
    have e1 : P' =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [this] with y hy; simp [hP', hy]
    have e2 : Q' =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [this] with y hy; simp [hQ', hy]
    simp [curl2, e1.fderiv_eq, e2.fderiv_eq]
  obtain ⟨hglob, hglobint⟩ := green_global hP'c hQ'c hcs hγ hT.le hper
  -- the curl agrees with the original one on `D`
  have hcurlD : ∀ x ∈ D, curl2 P' Q' x = curl2 P Q x := by
    intro x hx
    have hxK : ∀ y ∈ D, χ y = 1 := fun y hy => hχ1 y (Or.inl (subset_closure hy))
    have e1 : P' =ᶠ[nhds x] P := by
      filter_upwards [hDo.mem_nhds hx] with y hy; simp [hP', hxK y hy]
    have e2 : Q' =ᶠ[nhds x] Q := by
      filter_upwards [hDo.mem_nhds hx] with y hy; simp [hQ', hxK y hy]
    simp [curl2, e1.fderiv_eq, e2.fderiv_eq]
  have hnull : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ Set.range γ :=
    measure_eq_zero_iff_ae_notMem.1 (volume_range_eq_zero (hγ.differentiable one_ne_zero))
  refine ⟨?_, ?_⟩
  · have hcint : Integrable (curl2 P' Q') volume :=
      (continuous_curl2 hP'c hQ'c).integrable_of_hasCompactSupport hcs
    exact hcint.integrableOn.congr_fun (fun x hx => hcurlD x hx) hDo.measurableSet
  · have hLHS : (∫ t in (0 : ℝ)..T, (P' (γ t) * (deriv γ t).1 + Q' (γ t) * (deriv γ t).2)) =
        ∫ t in (0 : ℝ)..T, (P (γ t) * (deriv γ t).1 + Q (γ t) * (deriv γ t).2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : χ (γ t) = 1 := hχ1 _ (Or.inr ⟨t, rfl⟩)
      simp [hP', hQ', this]
    rw [← hLHS, hglob, ← integral_add_compl hDo.measurableSet hglobint]
    have hcompl : ∫ p in Dᶜ, windingNumber γ T p * curl2 P' Q' p = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' hDo.isClosed_compl.measurableSet]
      filter_upwards [hnull] with p hp hpD
      simp [hw0 p hpD hp]
    rw [hcompl, add_zero]
    have : ∫ p in D, windingNumber γ T p * curl2 P' Q' p = ∫ p in D, ε * curl2 P Q p := by
      refine setIntegral_congr_fun hDo.measurableSet fun x hx => ?_
      simp only [hw1 x hx, hcurlD x hx]
    rw [this, integral_const_mul]
    rfl

end TuriMath.BendixsonDulac
