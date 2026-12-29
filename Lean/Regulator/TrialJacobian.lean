import TrialScore
import JacobianRead

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (p : 0 < ρ) (a : 0 < η) (hb : 0 < β)
    (model : TrialIdentity B P U ρ η) (linkage : LocalScore W P)



def scoreMatrix (N : Expansion l M) (Y : Displacement l M) :=
  Jacobian.matrix N (Sum.elim Y (half M))

lemma bump_coordinate (i j : Slot l M) :
    HasDerivAt (fun s => ((bump x j s) i:ℂ)) ((1 : Matrix _ _ ℂ) i j) 0 := by
  have u : HasDerivAt (fun s => bump x j s i) ((Pi.single j 1 : Slot l M → ℝ) i) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single j 1 : Slot l M → ℝ) i)).const_add (x i) |>.congr_deriv
      (by rw [one_mul])
  have e : (((Pi.single j 1 : Slot l M → ℝ) i):ℂ) = (1 : Matrix _ _ ℂ) i j := by
    by_cases a : i = j <;> simp [a,Matrix.one_apply]
  rw [← e]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ u

lemma derivative_read {N : Expansion l M} (y : Rows loc (rawMark l M) hr (1/2) Y)
    (hu : Box u) (small : ‖argument u x‖ < 1/2)
    (e : ∀ i, evaluate (unitPoint u hu) (Y i) = (x i:ℂ)) (i j : Slot l M) :
    HasDerivAt (fun s => evaluateReal (N i) (argument u (bump x j s)))
      (evaluate (unitPoint u hu) (scoreMatrix N Y i j)) 0 := by
  have v (a) : evaluate (unitPoint u hu) (Sum.elim Y (half M) a) = (argument u x a:ℂ) := by
    rcases a with a|a
    · exact e a
    exact half_reads u hu a
  have t := joins (half_bound hr l M) y
  rw [scoreMatrix,Jacobian.read_matrix loc (rawMark l M) hr N t hu small v]
  have g : HasFDerivAt (evaluateReal (N i)) (fderiv ℝ (evaluateReal (N i)) (argument u x))
      (argument u (bump x j 0)) := by
    simpa only [bump,zero_smul,add_zero] using
      (SeriesGradient.derivative (N i) _ small).differentiableAt.hasFDerivAt
  have a : HasDerivAt (fun s => argument u (bump x j s))
      (Pi.single (.inl j) 1 : Letter l M → ℝ) 0 := by
    simp_rw [arg_bump]
    exact (ray_linear (Pi.single (.inl j) 1 : Letter l M → ℝ)).const_add (argument u x)
  refine (g.comp_hasDerivAt 0 a).congr_deriv ?_
  congr 1
  ext b
  by_cases e' : b = Sum.inl j <;> simp [e']

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
