import PureUniform
/-!
# Transferring exponential weights through the exact parent map
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Pure

open YMCS YMCS.Descent
open Filter Topology Finset Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows Torus.Vacuum.Slice.ScoreRows.Propagation
open Conversion Assembly Assembly.Inputs Assembly.Moving Assembly.Criterion Assembly.Smoothing.MatrixData
open YMCS.ImplicitRows YMCS.SpatialCost YMCS.RowSubstitution
open scoped Classical
variable {l : ℕ+} {M N : Shape}
    {β τ ρ r a K R D D₀ δ σ b J L₀ t : ℝ}
    {h : 0 < r} {ha : 0 < a}
    {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ}
    {n : ℕ}



open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Descent.First YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {k : ℤ} {p : Setup l τ k} {μ : ℝ} {B : Branch l M β τ F}
  {X : Site M → ℝ} {U V G : ℝ}

structure Soft (p : Setup l τ k) (X : Site M → ℝ) : Prop where
  positive : ∀ x, 0 < X x
  ratio : ∀ x y, X y ≤ X x * pointCost p x y

theorem soft_cost (p : Setup l τ k) (x : Site M) : Soft p (pointCost p x) := by
  refine ⟨fun _ => Real.exp_pos _,?_⟩
  intro i j
  rw [pointCost,pointCost,pointCost,← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) p.s₂.disk.data.pos.le)

theorem Soft.pull (h : Soft p X) : Soft p (X ∘ parent l M) := by
  refine ⟨fun i => h.positive _,?_⟩
  intro i j
  refine (h.ratio _ _).trans (mul_le_mul_of_nonneg_left ?_ (h.positive _).le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (parent_lip l (locate i) (locate j)) p.s₂.disk.data.pos.le

theorem price_at (v : p.s₂.r ≤ μ) (s : p.s₂.r ≤ 1) (x : Site (fine l M)) (y : Site M) :
    pointCost p (parent l M x) y ≤ Real.exp 3 * Powers.penalty μ l x y := by
  have e := (Propagation.iso l M).dist_eq (locate (parent l M x)) (locate y)
  have h := (dist_triangle (Slice.corner l M (parent l M x)) (scaledSite l x)
    (Slice.corner l M y)).trans (add_le_add (pin_bound x) le_rfl)
  change dist (pin l M (locate (parent l M x))) (pin l M (locate y)) ≤ _ at h
  rw [e] at h
  rw [pointCost,Powers.penalty,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left h p.s₂.disk.data.pos.le).trans ?_
  rw [mul_add]
  refine add_le_add (by linarith only [s]) ?_
  have y₀ := mul_le_mul_of_nonneg_right v
    (dist_nonneg (x:=scaledSite l x) (y:=Slice.corner l M y))
  apply y₀.trans
  rw [Slice.corner,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div,
    unitAt,unitAt,YMCS.Ward.Path.scaled (by positivity)]

#print axioms soft_cost
#print axioms Soft.pull
#print axioms price_at

end YMCS.Pure
