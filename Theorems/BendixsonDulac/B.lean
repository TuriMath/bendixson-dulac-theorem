import Mathlib

/-!
# Bendixson–Dulac theorem — statement B (Gauss, blind to A)

Source (Wikipedia, "Bendixson–Dulac theorem", citing Burton 2005, p. 318):
> if there exists a C¹ function φ(x, y) (called the Dulac function) such that the expression
> ∂(φf)/∂x + ∂(φg)/∂y has the same sign (≠ 0) almost everywhere in a simply connected region of
> the plane, then the plane autonomous system dx/dt = f(x, y), dy/dt = g(x, y) has no nonconstant
> periodic solutions lying entirely within the region. "Almost everywhere" means everywhere except
> possibly in a set of measure 0, such as a point or line.

Phrasing choices (elementary where faithful):
* the plane is `ℝ × ℝ`, a point is `(x, y)`; its Lebesgue measure is `MeasureTheory.volume`;
* the partial derivatives are written as one-variable `deriv`s of the slices
  `s ↦ φ (s, y) * f (s, y)` and `s ↦ φ (x, s) * g (x, s)`;
* "same sign almost everywhere" is "the set of points of R where the expression is `≤ 0`
  (resp. `≥ 0`) has measure zero";
* a solution is a pair of real functions `x y : ℝ → ℝ` with `x' = f (x, y)`, `y' = g (x, y)` at
  every time `t`, rather than one curve into `ℝ × ℝ`.

## Mapping, source → Lean (one line each)
* "a … region of the plane"                 ↦ `R : Set (ℝ × ℝ)`, `IsOpen R`, `IsConnected R`
* "simply connected"                        ↦ `SimplyConnectedSpace R` (R as a subspace)
* "plane autonomous system … f, g"          ↦ `f g : ℝ × ℝ → ℝ`, `ContDiffOn ℝ 1 f R`, `… g R`
                                              (C¹ on R: issue note, so the derivatives make sense)
* "there exists a C¹ function φ(x, y)"      ↦ `φ : ℝ × ℝ → ℝ`, `ContDiffOn ℝ 1 φ R`
* "∂(φf)/∂x + ∂(φg)/∂y"                     ↦ `dulacDiv f g φ p`
* "same sign (≠ 0) almost everywhere in R"  ↦ `volume {p | p ∈ R ∧ dulacDiv … p ≤ 0} = 0`
                                              `∨ volume {p | p ∈ R ∧ 0 ≤ dulacDiv … p} = 0`
* "solution of dx/dt = f, dy/dt = g"        ↦ `∀ t, HasDerivAt x (f (x t, y t)) t ∧ HasDerivAt y (g (x t, y t)) t`
* "periodic"                                ↦ `∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = y t`
* "nonconstant"                             ↦ `∃ s t, (x s, y s) ≠ (x t, y t)`
* "lying entirely within the region"        ↦ `∀ t, (x t, y t) ∈ R`
* "has no … periodic solutions"             ↦ `¬ ∃ x y, …`
-/

namespace TuriMath.BendixsonDulac.B

open MeasureTheory

/-- The Dulac expression `∂(φf)/∂x + ∂(φg)/∂y` at the point `p = (x, y)`, written with
one-variable derivatives of the horizontal and vertical slices. -/
noncomputable def dulacDiv (f g φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => φ (s, p.2) * f (s, p.2)) p.1 + deriv (fun s => φ (p.1, s) * g (p.1, s)) p.2

/-- `(x, y)` is a nonconstant periodic solution of `x' = f (x, y)`, `y' = g (x, y)` lying in `R`. -/
def IsNonconstPeriodicSolIn (f g : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) (x y : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (f (x t, y t)) t ∧ HasDerivAt y (g (x t, y t)) t) ∧
  (∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
  (∃ s t, (x s, y s) ≠ (x t, y t)) ∧
  (∀ t, (x t, y t) ∈ R)

/-- **Bendixson–Dulac.** -/
def Statement : Prop :=
  ∀ (R : Set (ℝ × ℝ)), IsOpen R → IsConnected R → SimplyConnectedSpace R →
  ∀ (f g φ : ℝ × ℝ → ℝ), ContDiffOn ℝ 1 f R → ContDiffOn ℝ 1 g R → ContDiffOn ℝ 1 φ R →
    (volume {p | p ∈ R ∧ dulacDiv f g φ p ≤ 0} = 0 ∨
     volume {p | p ∈ R ∧ 0 ≤ dulacDiv f g φ p} = 0) →
    ¬ ∃ x y : ℝ → ℝ, IsNonconstPeriodicSolIn f g R x y

/-! ## Sanity section -/

section Sanity

/-- The whole plane is a simply connected region. -/
theorem univ_simplyConnected : SimplyConnectedSpace (Set.univ : Set (ℝ × ℝ)) := by
  have := (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ))).contractibleSpace Set.univ_nonempty
  infer_instance

/-- Concrete case: `f = x`, `g = y`, `φ = 1` (Bendixson's case). At every point the expression is
`∂x/∂x + ∂y/∂y = 1 + 1 = 2`. -/
example (p : ℝ × ℝ) : dulacDiv (fun q => q.1) (fun q => q.2) (fun _ => 1) p = 2 := by
  simp only [dulacDiv, one_mul, deriv_id'']
  norm_num

/-- Concrete case at the point `(3, 5)`: `f = x * y`, `g = 0`, `φ = 1` gives `∂(xy)/∂x = y = 5`. -/
example : dulacDiv (fun q => q.1 * q.2) (fun _ => 0) (fun _ => 1) (3, 5) = 5 := by
  simp only [dulacDiv, one_mul, deriv_const]
  rw [show (fun s : ℝ => s * 5) = fun s => s * 5 from rfl, deriv_mul_const_field', deriv_id'']
  norm_num

/-- All hypotheses hold at once: `R = ℝ²`, `f = x`, `g = y`, `φ = 1`; the expression is `2 > 0`
everywhere, so the bad set is empty. -/
example : ∃ (R : Set (ℝ × ℝ)) (f g φ : ℝ × ℝ → ℝ),
    IsOpen R ∧ IsConnected R ∧ SimplyConnectedSpace R ∧
    ContDiffOn ℝ 1 f R ∧ ContDiffOn ℝ 1 g R ∧ ContDiffOn ℝ 1 φ R ∧
    (volume {p | p ∈ R ∧ dulacDiv f g φ p ≤ 0} = 0 ∨
     volume {p | p ∈ R ∧ 0 ≤ dulacDiv f g φ p} = 0) := by
  refine ⟨Set.univ, fun q => q.1, fun q => q.2, fun _ => 1, isOpen_univ, isConnected_univ,
    univ_simplyConnected, contDiff_fst.contDiffOn, contDiff_snd.contDiffOn,
    contDiff_const.contDiffOn, Or.inl ?_⟩
  have h : {p : ℝ × ℝ | p ∈ Set.univ ∧ dulacDiv (fun q => q.1) (fun q => q.2) (fun _ => 1) p ≤ 0}
      = ∅ := by
    ext p
    simp only [dulacDiv, one_mul, deriv_id'', Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_le]
    norm_num
  rw [h, measure_empty]

/-- The solution notion is not vacuous: the rotation `x' = -y`, `y' = x` has the nonconstant
periodic solution `(cos t, sin t)` (period `2π`) in the plane. (Its expression is `0`, so the
theorem's sign hypothesis fails there, as it must.) -/
example : IsNonconstPeriodicSolIn (fun q => -q.2) (fun q => q.1) Set.univ Real.cos Real.sin := by
  refine ⟨fun t => ⟨?_, ?_⟩, ⟨2 * Real.pi, by positivity, fun t => ⟨?_, ?_⟩⟩,
    ⟨0, Real.pi, ?_⟩, fun _ => Set.mem_univ _⟩
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact Real.cos_periodic t
  · exact Real.sin_periodic t
  · simp [Prod.ext_iff]
    norm_num

/-- Concrete check of the sign hypothesis failing for the rotation: the expression is `0` at `(1, 2)`
(`∂(-y)/∂x + ∂x/∂y = 0 + 0`). -/
example : dulacDiv (fun q => -q.2) (fun q => q.1) (fun _ => 1) (1, 2) = 0 := by
  simp [dulacDiv]

end Sanity

end TuriMath.BendixsonDulac.B
