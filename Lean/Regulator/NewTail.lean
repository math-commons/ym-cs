import StationaryValue

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}

variable {X Z : I → Series J} {T : J → Series J}
  {N U : I → Series (I ⊕ J)}

variable (x : Y) (A : Series J) (Q : Series I) (R E : Series (I ⊕ J))


theorem next_bound (s : 0 < d) (h : 2*d ≤ 1/8)
    (k : 0 ≤ K) (b : Rows q q hr (1/2) T)
    (f : Pair p q hr d K N U T X Z)
    (a : cost (w p hr {x}) Q ≤ C) (g : cost (w (Sum.elim p q) hr {x}) R ≤ d)
    (n : ℕ) {B V : ℝ}
    (y : cost (w q hr {x}) (fromDegree n (polynomial A Q R Z T)) ≤ B)
    (z : cost (w (Sum.elim p q) hr {x}) E ≤ V) :
    cost (w q hr {x}) (fromDegree n (output A Q R E X T)) ≤ B + (16*C+4)*d*K + V := by
  have v := value_change _ _ _ x A Q R s h k b f a g
  have e : output A Q R E X T =
      polynomial A Q R Z T + (polynomial A Q R X T - polynomial A Q R Z T) +
      subst E (Sum.elim X T) := by rw [output,add_sub_cancel]
  rw [e,high_add,high_add]
  refine (addCost _ _ _).trans (add_le_add ((addCost _ _ _).trans
    (add_le_add y ((select_bound _ _ _).trans v))) ?_)
  exact (select_bound _ _ _).trans ((move_cost _ _ _ _ _
    (joins b (fun i => (f.shifted i).trans (by linarith)))).trans z)

end
end YMCS.ClassicalTail
