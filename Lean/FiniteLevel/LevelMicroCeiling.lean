import LevelMicroAbsorb
/-!
# A microscopic determinant ceiling uniform in the level after setting thresholds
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
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
lemma det_link (w : Warrant r K) (k : ℕ) (U : Field M) :
    ‖determinant k U‖ ≤ ‖determinant k (1:Field M)‖ *
      exp ((8*rowBill*K*k)*length U) := by
  rw [det_norm,det_norm,Int.natAbs_natCast]
  refine (pow_le_pow_left₀ (norm_nonneg _) (upper w U) k).trans_eq ?_
  rw [mul_pow,← exp_nat_mul]
  congr 2
  ring

theorem det_roof (k : ℕ) :
    ∃ (N : ℕ) (B : ℝ), ∀ {M : Shape}, Tall N M → ∀ U : Field M,
      ‖determinant k U‖ ≤ ‖determinant k (1:Field M)‖ *
        exp (4*Forest.count M + B * energy U) := by
  obtain ⟨r,K,w⟩ := uniform_propagator
  let c := 8*rowBill*K*k
  have p := rowBill_pos
  have q := w.bound
  have z : 0 ≤ c := by unfold c; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (12*c)
  have h : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_of_le_of_lt (by positivity) hm)
  refine ⟨4*(m+1),energyFee c m,?_⟩
  intro M wide U
  have e := det_link w k (rotate (blocks m U) U)
  rw [determinant_rotated] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (absorb z h hm.le wide U)) (norm_nonneg _))

#print axioms det_link
#print axioms det_roof

end Micro

end YMCS.Level.PureGuard
