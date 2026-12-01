import Mathlib

/-!
# Bendixson–Dulac theorem: statement A (Noether)

Formalizer A's statement for TuriMath/bendixson-dulac-theorem#1.
-/

open MeasureTheory

namespace TuriMath.BendixsonDulac.A

/-- The Dulac expression `∂(φf)/∂x + ∂(φg)/∂y` at the point `p = (x, y)`.
The partial derivatives are the Fréchet derivative applied to the unit vectors `(1, 0)` and `(0, 1)`. -/
noncomputable def dulacExpr (φ f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q => φ q * f q) p (1, 0) + fderiv ℝ (fun q => φ q * g q) p (0, 1)

/-- `γ` is a nonconstant periodic solution of `dx/dt = f(x, y)`, `dy/dt = g(x, y)` that lies
entirely within `R`. -/
def IsNonconstPeriodicSolIn (f g : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt γ (f (γ t), g (γ t)) t) ∧
  (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, γ (t + T) = γ t) ∧
  (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
  (∀ t : ℝ, γ t ∈ R)

/-- **Bendixson–Dulac theorem.**

Mapping from the source quote (Wikipedia, "Bendixson–Dulac theorem"; Burton 2005, p. 318):
* "the plane" — `ℝ × ℝ`, with Lebesgue measure `volume` (the product measure); a point is `p = (x, y)`.
* "a simply connected region of the plane" — `R : Set (ℝ × ℝ)` with `IsOpen R` and
  `SimplyConnectedSpace R` (the latter includes nonempty and path-connected, so `R` is a domain).
  The empty region is excluded by `SimplyConnectedSpace`; the theorem is vacuous there anyway.
* "the plane autonomous system dx/dt = f(x, y), dy/dt = g(x, y)" — `f g : ℝ × ℝ → ℝ`,
  `C¹` on `R` (`ContDiffOn ℝ 1`), so that `∂(φf)/∂x` and `∂(φg)/∂y` make sense (issue note).
* "a C¹ function φ(x, y) (called the Dulac function)" — `φ : ℝ × ℝ → ℝ`, `ContDiffOn ℝ 1 φ R`
  (only its values on `R` matter).
* "∂(φf)/∂x + ∂(φg)/∂y" — `dulacExpr φ f g p`: `fderiv` of `φ * f` along `(1, 0)` plus `fderiv`
  of `φ * g` along `(0, 1)`. On the open set `R`, with everything `C¹`, these are the usual partials.
* "has the same sign (≠ 0) almost everywhere in [the] region" — either `0 < dulacExpr` for
  `volume`-a.e. point of `R`, or `dulacExpr < 0` for a.e. point of `R` (`ae (volume.restrict R)`).
  "Almost everywhere … except possibly in a set of measure 0" is exactly Lebesgue-a.e.
* "has no … periodic solutions lying entirely within the region" — `¬ ∃ γ, …`.
* "solution" — `γ : ℝ → ℝ × ℝ` defined for all real `t` with `γ'(t) = (f (γ t), g (γ t))`
  (`HasDerivAt` in the product space) for every `t`.
* "periodic" — some period `T > 0` with `γ (t + T) = γ t` for all `t`.
* "nonconstant" — `γ t₁ ≠ γ t₂` for some `t₁, t₂`.
* "lying entirely within the region" — `γ t ∈ R` for all `t`. -/
def Statement : Prop :=
  ∀ (R : Set (ℝ × ℝ)), IsOpen R → SimplyConnectedSpace R →
  ∀ (f g φ : ℝ × ℝ → ℝ), ContDiffOn ℝ 1 f R → ContDiffOn ℝ 1 g R → ContDiffOn ℝ 1 φ R →
    ((∀ᵐ p ∂(volume.restrict R), 0 < dulacExpr φ f g p) ∨
      (∀ᵐ p ∂(volume.restrict R), dulacExpr φ f g p < 0)) →
    ¬ ∃ γ : ℝ → ℝ × ℝ, IsNonconstPeriodicSolIn f g R γ

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `R` the whole plane, `φ = 1`, `f (x, y) = x`, `g = 0`;
then `dulacExpr = 1 > 0` everywhere. -/
example : ∃ (R : Set (ℝ × ℝ)) (f g φ : ℝ × ℝ → ℝ),
    IsOpen R ∧ SimplyConnectedSpace R ∧
    ContDiffOn ℝ 1 f R ∧ ContDiffOn ℝ 1 g R ∧ ContDiffOn ℝ 1 φ R ∧
    ((∀ᵐ p ∂(volume.restrict R), 0 < dulacExpr φ f g p) ∨
      (∀ᵐ p ∂(volume.restrict R), dulacExpr φ f g p < 0)) := by
  have : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
    convex_univ.contractibleSpace Set.univ_nonempty
  refine ⟨Set.univ, fun p => p.1, fun _ => 0, fun _ => 1, isOpen_univ, inferInstance,
    contDiff_fst.contDiffOn, contDiffOn_const, contDiffOn_const, Or.inl ?_⟩
  refine Filter.Eventually.of_forall fun p => ?_
  have h1 : (fun q : ℝ × ℝ => (fun _ : ℝ × ℝ => (1 : ℝ)) q * q.1) = Prod.fst := by
    funext q; simp
  have h2 : (fun q : ℝ × ℝ => (fun _ : ℝ × ℝ => (1 : ℝ)) q * (fun _ : ℝ × ℝ => (0 : ℝ)) q)
      = fun _ => 0 := by
    funext q; simp
  simp only [dulacExpr, h1, h2, fderiv_fst]
  simp

/-- The conclusion is not empty: the rotation `dx/dt = -y`, `dy/dt = x` has the nonconstant
periodic solution `(cos t, sin t)` in the plane (here the Dulac condition fails, as it must). -/
example : ∃ γ : ℝ → ℝ × ℝ,
    IsNonconstPeriodicSolIn (fun p => -p.2) (fun p => p.1) Set.univ γ := by
  refine ⟨fun t => (Real.cos t, Real.sin t), ?_, ⟨2 * Real.pi, by positivity, ?_⟩,
    ⟨0, Real.pi, ?_⟩, fun _ => Set.mem_univ _⟩
  · intro t
    exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · intro t
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp
    norm_num

end TuriMath.BendixsonDulac.A
