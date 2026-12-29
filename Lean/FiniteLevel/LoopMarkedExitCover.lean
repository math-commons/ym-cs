import LoopMarkedExitAllowance
/-!
# Uniform signed prefix envelope without any lower bound on depth
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {μ κ : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (arc : Reach C w σ μ κ) (all : ∀ j k, (w j k).claimed)
    (ok : C.valid) {I : ℕ}
    (rp : I ≤ i → Room s δ w₁ β d μ (offset κ μ σ) B₀ i)
    (out : Panel.Output C π₁ e w₁)

def uniformBill (n : ℕ) (s : Scale l m H) (δ w₁ β₀ : ℝ)
    (d : ℕ+) (μ κ B₀ σ : ℝ) (I : ℕ) :=
  max 0 (max (n/β₀*earlyCost s δ w₁ d I)
    (n/β₀*excess s δ w₁ d μ (offset κ μ σ) B₀ (creditAt σ 1)))

include a g po hb mu lrg multi b₀ arc all ok rp out in
theorem universal_cover (time : 1 ≤ β) (u : 0 < i) :
    CoversRatio C π₁ (Real.exp (uniformBill n s δ w₁ β₀ d μ κ B₀ σ I - selfRate C π₁)) := by
  apply covers_from_ratio C π₁ ok u
  intro v z
  obtain ⟨V,T,K₁,X,f,q⟩ := out
  refine ⟨(q.2.2 v z).1,?_⟩
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  have s : ‖adjusted C π₁ v‖ = Real.exp (selfRate C π₁)*‖rawRatio C π₁ v‖ := by
    rw [adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [← s]
  by_cases p : I ≤ i
  · have t : Distant C w l i σ 1 := ⟨zero_lt_one,fun j k h => (h (all j k)).elim⟩
    have y := from_input C π₁ e a g po hb w mu lrg multi b₀ arc t (rp p) ⟨V,T,K₁,X,f,q⟩
    have b := Control.predict_solo C π₁ e a g hb w mu lrg multi b₀ arc t (rp p) y all v z
    refine (norm_le_norm_sub_add _ (stationary C π₁ v)).trans ?_
    exact (add_le_add b (C.bound _)).trans ((sub_add_cancel _ _).le.trans
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨P,y⟩ := extract C π₁ e a g f.2.1
  exact (early_adjusted C π₁ e a g y u v z hb f (not_le.mp p).le time).trans
    (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _)))

#print axioms uniformBill
#print axioms universal_cover
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

