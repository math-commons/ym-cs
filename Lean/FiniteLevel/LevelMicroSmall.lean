import LevelMicroLow
/-!
# Uniform one-site price at fixed level once the microscopic mesh is fine
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
lemma tiny (k : ℕ) (hp : 0 < K) (hy : 0 < η) :
    ∃ ε, 0 < ε ∧ ε ≤ η ∧ 6 * ε * rowBill * K ≤ 1/2 ∧
      (k:ℝ) * (48 * ε * rowBill * K) ≤ 1 := by
  have r₀ := rowBill_pos
  have c : 0 < (k+1:ℝ)*48*rowBill*K := by positivity
  refine ⟨min η (1/((k+1:ℝ)*48*rowBill*K)),by positivity,min_le_left _ _,?_⟩
  let d := min η (1/((k+1:ℝ)*48*rowBill*K))
  have e : d*((k+1:ℝ)*48*rowBill*K) ≤ 1 := (le_div_iff₀ c).mp (min_le_right _ _)
  have dp : 0 < d := by unfold d; positivity
  change 6*d*rowBill*K ≤ 1/2 ∧ (k:ℝ)*(48*d*rowBill*K) ≤ 1
  constructor <;> linarith only [e,show 0 ≤ d*rowBill*K by positivity,
    show 0 ≤ k*d*rowBill*K by positivity]

theorem eventual_det (k : ℕ) : ∀ᶠ β : ℝ in atTop,
    ∀ {M : Shape} {U : Field M}, (∀ e, defect (U e) ≤ β⁻¹) →
      ‖determinant k (1:Field M)‖ ≤ ‖determinant k U‖ * exp (Forest.count M) := by
  obtain ⟨r,K,w⟩ := uniform_propagator
  obtain ⟨r₀,K₀,ρ,η,p⟩ := window_exists
  obtain ⟨ε,pos,h,sm,b⟩ := tiny k w.bound p.pos
  filter_upwards [Combined.inner_scales ε 1 pos zero_lt_one] with β hb M U near₀
  have s := Combined.is_small hb.1 hb.2.2.1 near₀
  have u := lower w (nonsingular p (small_mono s h)) (fun e => (s e).le) sm
  rw [det_norm,det_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) u _).trans ?_
  rw [mul_pow,← exp_nat_mul,Int.natAbs_natCast]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Forest.count_pos M).le b

#print axioms eventual_det

end Micro

end YMCS.Level.PureGuard
