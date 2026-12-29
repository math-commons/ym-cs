import LoopMarkedPairSumCasimir
/-!
# Normalized pair scalars reduce to a single open interval contraction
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

def Arc (p : Panel.Rule n) (i j : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ D : Fin n → Block, (∀ k ∈ S, D k = 1) → ∀ a : Axis,
    p.fn (pinned i (pinned j D (generator a)) (generator a)) = - p.fn D

def scalar (y : ℝ) : ℂ := -((3*y:ℝ):ℂ)/2

lemma disjoint_of_mem {S : Finset (Fin n)} (x : Disjoint (footprint e U) S)
    (h : i ∈ S) : i ∉ footprint e U := fun f => disjoint_left.mp x f h

theorem balanced_pair (u : i ≠ j) (v : i ∈ S) (w : j ∈ S) (k : Arc p i j S)
    (h : Disjoint (footprint (Panel.labels g) U) S) :
    Rod.node p (Panel.factor d) (Panel.labels g) U (cross (Panel.labels g) i j y) =
      scalar y * Rod.node p (Panel.factor d) (Panel.labels g) U 1 := by
  let D := Ink.test (Panel.labels g) U 1
  have b : ∀ k ∈ S, D k = 1 :=
    fun k t => pin_unit _ _ _ (disjoint_of_mem _ _ _ h t)
  have z := k D b
  rw [separated,map_smul,map_sum,Rod.baseline,Panel.weighted,Complex.real_smul]
  have t (a) := at_two i j (generator a) (generator a) g p U u
    (disjoint_of_mem _ _ _ h v) (disjoint_of_mem _ _ _ h w)
  simp_rw [t]
  simp only [put,LinearMap.coe_mk,AddHom.coe_mk]
  dsimp only [D] at z
  simp_rw [z,sum_const,card_univ]
  simp [Axis,scalar]
  ring

#print axioms Arc
#print axioms scalar
#print axioms balanced_pair
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

