import LoopMarkedRodNorm
/-!
# Equality modulo all colliding matrix-slot monomials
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace

def indist : Prop :=
  ∀ H : Series (Fin m), Panel.decode p a e 1 (F*H) = Panel.decode p a e 1 (G*H)

def injective (e : Fin m → Fin n × Color × Color) (U : Finset (Fin m)) :=
  Set.InjOn (slot e) (U : Set (Fin m))

lemma missing (h : ¬ injective e U) : node p a e U F = 0 := by
  unfold injective Set.InjOn at h
  push Not at h
  obtain ⟨i,x,j,y,g,h⟩ := h
  exact node_twice _ _ _ _ _ i j x y h g.symm

theorem same (h : ∀ U, injective e U → entry (Square.key U) F = entry (Square.key U) G) :
    indist p a e F G := by
  intro H
  rw [contact_sum,contact_sum]
  apply sum_congr rfl
  intro U _
  by_cases k : injective e U
  · rw [h U k]
  rw [← exact_node,missing _ _ _ _ _ k,mul_zero,mul_zero]

variable {p a e F G}
theorem indist.power (h : indist p a e F G) (k : ℕ) : indist p a e (F^k) (G^k) := by
  induction k with
  | zero => intro H; rw [pow_zero,pow_zero]
  | succ k ih =>
    intro H
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,h _,mul_left_comm G _ H,ih _,
      mul_left_comm (G^k)]

#print axioms indist
#print axioms missing
#print axioms same
#print axioms indist.power
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

