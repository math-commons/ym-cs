import LoopMarkedPairSumCompose
/-!
# Containing intervals, residual cross-contour pairs and explicit scalar prices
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
open Matrix
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)
variable (S : Finset (Fin n))
variable (d₀ : ℕ+)

structure Choice (p : Panel.Rule n) (i j : Fin n) where
  hull : Finset (Fin n)
  left : i ∈ hull
  right : j ∈ hull
  claimed : Prop
  arc : claimed → i ≠ j → Arc p i j hull

def residual (p : Panel.Rule n) (i j : Fin n) : Choice p i j :=
  ⟨{i,j},by simp,by simp,False,fun h => h.elim⟩

def interval (p : Panel.Rule n) (i j : Fin n) (S : Finset (Fin n))
    (u : i ∈ S) (v : j ∈ S) (h : i ≠ j → Arc p i j S) : Choice p i j :=
  ⟨S,u,v,True,fun _ => h⟩

def Choice.amount {p : Panel.Rule n} {i j : Fin n} (w : Choice p i j) (y : ℝ) :=
  if w.claimed ∧ i ≠ j then scalar y else 0

lemma scalar_norm : ‖scalar y‖ = 3*|y|/2 := by
  rw [scalar,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),Complex.norm_ofNat]

lemma scaled_norm : ‖solo y‖ = 3*|y|/2 := by
  change ‖scalar y • (1:Block)‖ = _
  rw [norm_smul,scalar_norm,norm_one,mul_one]

lemma copies_one (d : ℕ+) : 1 ≤ copies d := by
  unfold copies
  have t : (1:ℝ) ≤ d.val := by exact_mod_cast d.pos
  linarith

lemma charge_nn (d : ℕ+) : 0 ≤ copies d := zero_le_one.trans (copies_one d)

#print axioms residual
#print axioms interval
#print axioms scalar_norm
#print axioms scaled_norm
#print axioms copies_one
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

