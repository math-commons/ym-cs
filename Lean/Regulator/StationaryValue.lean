import DisplacementPair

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


def polynomial (X : I → Series J) (T : J → Series J) :=
  A + subst (fromDegree 2 Q) X + subst R (Sum.elim X T)

def output (X : I → Series J) (T : J → Series J) :=
  polynomial A Q R X T + subst E (Sum.elim X T)

lemma high_add (n : ℕ) (F G : Series J) :
    fromDegree n (F+G) = fromDegree n F + fromDegree n G := by
  apply same
  intro m
  simp only [fromDegree,select_entry,AbsoluteSeries.add]
  split <;> simp

theorem value_change (s : 0 < d) (h : 2*d ≤ 1/8)
    (k : 0 ≤ K) (b : Rows q q hr (1/2) T)
    (f : Pair p q hr d K N U T X Z)
    (a : cost (w p hr {x}) Q ≤ C) (g : cost (w (Sum.elim p q) hr {x}) R ≤ d) :
    cost (w q hr {x}) (polynomial A Q R X T - polynomial A Q R Z T) ≤
      (16*C+4)*d*K := by
  have j : 2*d = 4*d/2 := by ring
  have y := f.shifted
  have z := f.unshifted
  have v := difference _ _ _ x R
    (joins b (fun i => (y i).trans (by linarith)))
    (joins b (fun i => (z i).trans (by linarith)))
    (by positivity : 0 ≤ 2*K) (delta _ _ _ (by positivity) f.close T)
  rw [j] at y z
  have m := quadratic _ _ _ x Q (by positivity : 0 < 4*d) (by linarith)
    y z (by positivity) f.close
  rw [polynomial,polynomial,add_sub_add_comm,add_sub_add_left_eq_sub]
  refine (addCost _ _ _).trans ((add_le_add (m.trans (mul_le_mul_of_nonneg_right
    a (by positivity))) (v.trans (mul_le_mul_of_nonneg_right g (by positivity)))).trans_eq ?_)
  ring

end
end YMCS.ClassicalTail
