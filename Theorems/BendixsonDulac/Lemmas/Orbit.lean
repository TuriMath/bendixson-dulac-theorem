import Theorems.BendixsonDulac.A

/-!
# Lemma 2, part 1 (issue #4): minimal period and injectivity of a periodic orbit

A nonconstant periodic solution of a `C¹` planar system has a minimal period `T`, and is
injective on `[0, T)` (uniqueness of solutions of ODEs).
-/

namespace TuriMath.BendixsonDulac

open Set TuriMath.BendixsonDulac.A

section Uniqueness

variable {R : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}

/-- Uniqueness of full solutions that stay in a compact subset of the region. -/
theorem ode_unique (hR : IsOpen R) (hF : ContDiffOn ℝ 1 F R) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hSR : S ⊆ R) {y z : ℝ → ℝ × ℝ}
    (hy : ∀ t, HasDerivAt y (F (y t)) t) (hyS : ∀ t, y t ∈ S)
    (hz : ∀ t, HasDerivAt z (F (z t)) t) (hzS : ∀ t, z t ∈ S) {t₀ : ℝ} (h : y t₀ = z t₀) :
    y = z := by
  have hlip : ∃ K, LipschitzOnWith K F S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    intro x hx
    obtain ⟨K, t, ht, hl⟩ := ((hF.contDiffAt (hR.mem_nhds (hSR hx)))).exists_lipschitzOnWith
    exact ⟨K, S ∩ t, inter_mem_nhdsWithin S ht, hl.mono inter_subset_right⟩
  obtain ⟨K, hK⟩ := hlip
  exact ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => S) (K := K)
    (fun _ => hK) (fun t => ⟨hy t, hyS t⟩) (fun t => ⟨hz t, hzS t⟩) h

end Uniqueness

variable {f g : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ}

/-- The planar field of the system. -/
abbrev vec (f g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun q => (f q, g q)

theorem compact_range_of (hγ : IsNonconstPeriodicSolIn f g R γ) :
    IsCompact (range γ) := by
  obtain ⟨hder, ⟨T, hT, hper⟩, -, -⟩ := hγ
  exact Function.Periodic.compact_of_continuous (f := γ) (c := T) hper hT.ne'
    (continuous_iff_continuousAt.2 fun t => (hder t).continuousAt)

/-- If a solution takes the same value at two times, `s₂ - s₁` is a period. -/
theorem period_of_eq (hR : IsOpen R) (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    (hγ : IsNonconstPeriodicSolIn f g R γ) {s₁ s₂ : ℝ} (he : γ s₁ = γ s₂) :
    ∀ t, γ (t + (s₂ - s₁)) = γ t := by
  have hrc := compact_range_of hγ
  obtain ⟨hder, -, -, hmem⟩ := hγ
  have key := ode_unique hR (hf.prodMk hg) (S := range γ) hrc
    (Set.range_subset_iff.2 hmem) (y := γ) (z := fun t => γ (t + (s₂ - s₁)))
    hder (fun t => ⟨t, rfl⟩)
    (fun t => (hder (t + (s₂ - s₁))).comp_add_const t (s₂ - s₁)) (fun t => ⟨_, rfl⟩)
    (t₀ := s₁) (by simp [he])
  intro t
  exact (congrFun key t).symm

/-- A solution through a zero of the field is constant. -/
theorem const_of_zero (hR : IsOpen R) (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    (hγ : IsNonconstPeriodicSolIn f g R γ) {s : ℝ} (h0 : f (γ s) = 0 ∧ g (γ s) = 0) :
    ∀ t, γ t = γ s := by
  have hrc := compact_range_of hγ
  obtain ⟨hder, -, -, hmem⟩ := hγ
  have key := ode_unique hR (hf.prodMk hg) (S := range γ) hrc
    (Set.range_subset_iff.2 hmem) (y := γ) (z := fun _ => γ s)
    hder (fun t => ⟨t, rfl⟩)
    (fun t => by simp only [h0.1, h0.2]; exact hasDerivAt_const t (γ s)) (fun t => ⟨s, rfl⟩)
    (t₀ := s) rfl
  exact fun t => congrFun key t

/-- A nonconstant periodic solution has a minimal period, and is injective on `[0, T)`. -/
theorem exists_minimal_period (hR : IsOpen R) (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    (hγ : IsNonconstPeriodicSolIn f g R γ) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
      ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, γ s = γ t → s = t := by
  have hγ' := hγ
  obtain ⟨hder, ⟨T₀, hT₀, hper₀⟩, ⟨t₁, t₂, hne⟩, hmem⟩ := hγ
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  let S : AddSubgroup ℝ :=
    { carrier := {c | ∀ t, γ (t + c) = γ t}
      zero_mem' := fun t => by simp
      add_mem' := fun {a b} ha hb t => by rw [← add_assoc]; exact (hb (t + a)).trans (ha t)
      neg_mem' := fun {a} ha t => by
        have := ha (t + -a)
        simp at this ⊢
        exact this.symm }
  have hSmem : ∀ c, c ∈ S ↔ ∀ t, γ (t + c) = γ t := fun c => Iff.rfl
  have hSclosed : IsClosed (S : Set ℝ) := by
    have : (S : Set ℝ) = ⋂ t, (fun c => γ (t + c)) ⁻¹' {γ t} := by
      ext c; simp [S]
    rw [this]
    exact isClosed_iInter fun t => isClosed_singleton.preimage (by fun_prop)
  have hbot : S ≠ ⊥ := by
    intro h
    have : T₀ ∈ S := hper₀
    rw [h] at this
    exact hT₀.ne' (by simpa using this)
  have hnd : ¬ Dense (S : Set ℝ) := by
    intro hd
    have huniv : (S : Set ℝ) = univ := by
      rw [← hSclosed.closure_eq, hd.closure_eq]
    apply hne
    have h1 : ∀ c, γ c = γ 0 := fun c => by
      have : c ∈ (S : Set ℝ) := huniv ▸ mem_univ c
      simpa using this 0
    rw [h1 t₁, h1 t₂]
  have hmin : ∃ a : ℝ, IsLeast {x : ℝ | x ∈ S ∧ 0 < x} a := by
    by_contra h
    exact hnd (AddSubgroup.dense_of_no_min S hbot h)
  obtain ⟨T, ⟨hTS, hTpos⟩, hTleast⟩ := hmin
  refine ⟨T, hTpos, hTS, ?_⟩
  have hltmin : ∀ s t, s < t → γ s = γ t → T ≤ t - s := by
    intro s t hlt he
    exact hTleast ⟨period_of_eq hR hf hg hγ' he, by linarith⟩
  intro s hs t ht he
  by_contra hst
  rcases lt_or_gt_of_ne hst with h | h
  · have := hltmin s t h he; linarith [hs.1, ht.2]
  · have := hltmin t s h he.symm; linarith [ht.1, hs.2]

end TuriMath.BendixsonDulac
