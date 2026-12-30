import WSignalPressure
/-!
# Riesz realization of the exact one-colour Wilson Gram in each shell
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open scoped RealInnerProductSpace
variable {M : Shape} {l : ℕ+} {ε δ : ℝ} {n : ℕ}
    (P Q : Ball.Map (Free l M))
    (u : Space2 l M)
    (U : Fin n → Model l M ε δ)
    (w : Fin n → ℝ)

def vector (P : Ball.Map (Free l M)) : Space2 l M :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun a => rows P 0 (i,a)))

lemma vector_read : ⟪vector P,u⟫ = P u.ofLp 0 := by
  rw [← row_value P]
  change _ = Ball.form (rows P 0) u.ofLp
  rw [Ball.form,Fintype.sum_prod_type,PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro a _
  rw [Real.inner_apply]
  rfl

lemma vector_pair (p : natural P) (q : natural Q) :
    ⟪vector P,vector Q⟫ = pairing P Q := by
  rw [vector_read,← row_value P]
  exact (equivariant_gram p.equivariant q.equivariant 0 0).trans (if_pos rfl)

def rowSignal (U : Fin n → Model l M ε δ) (i : Fin n) : Space2 l M :=
  ε • vector (U i).p

lemma row_pair (i j : Fin n) :
    ⟪rowSignal U i,rowSignal U j⟫ = PairSum.gram U i j := by
  rw [rowSignal,rowSignal,real_inner_smul_left,real_inner_smul_right,
    vector_pair _ _ (U i).linear.turns (U j).linear.turns,PairSum.gram,pow_two,mul_assoc]

#print axioms vector_read
#print axioms vector_pair
#print axioms row_pair
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
