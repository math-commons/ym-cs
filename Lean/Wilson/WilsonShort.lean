import WilsonTwoCharges
/-!
# An early-prefix ratio bound allowing an external real charge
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


variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)

include f y z u hb a g in
theorem early_external {I : ℕ} (cash : ℝ)
    (j : cash ≤ i*feePerLayer s δ β₀ w₁ n) (short : i ≤ I) (p : 1 ≤ β) :
    ‖(Real.exp cash:ℂ) * rawRatio C π₁ v‖ ≤ Real.exp (n/β₀ * earlyCost s δ w₁ d I) := by
  have w := zero_lt_one.trans_le p
  have p₀ : 0 < β₀ := by rw [← π₁.scales]; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (early_ratio C π₁ e y u v z hb f)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := row_nn s a.cut p₀ g
  have c := coefficient_nn d
  have m := (tag_bound (s:=s) e g a.cut p₀ p)
  have u₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short)
    (show 0 ≤ feePerLayer s δ β₀ w₁ n by unfold feePerLayer; positivity)
  have u₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short)
    (show 0 ≤ 2*((n:ℝ)*(coefficient d*rowFee s δ β₀ w₁)) by positivity)
  refine (add_le_add (j.trans u₁) (add_le_add u₂ m)).trans (le_of_eq ?_)
  rw [earlyCost,feePerLayer,row_unit s δ β₀ w₁]
  ring

include a g in
lemma full_of_output (out : Panel.Output C π₁ e w₁) :
    selfRate C π₁ ≤ i*feePerLayer s δ β₀ w₁ n := by
  obtain ⟨_,_,_,_,f,_⟩ := out
  obtain ⟨_,y⟩ := extract C π₁ e a g f.2.1
  exact y.fullCharge C π₁ e a.cut

#print axioms early_external
#print axioms full_of_output
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
