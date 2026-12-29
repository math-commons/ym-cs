import WeightedChange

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


lemma delta (e : 0 ≤ ε) (c : Rows p q hr ε (X-Z)) (T : J → Series J) :
    Rows (Sum.elim p q) q hr ε (Sum.elim X T - Sum.elim Z T) := by
  rintro (i|j)
  · exact c i
  simp [zeroCost,e]

def Stationary (N : I → Series (I ⊕ J)) (T : J → Series J) (X : I → Series J) :=
  ∀ i, X i = subst (N i) (Sum.elim X T)

lemma find [Fintype I] (n : Rows p (Sum.elim p q) hr d N) (u : d ≤ 1/8)
    (b : Rows q q hr (1/2) T) : ∃ X, Rows p q hr d X ∧ Stationary N T X := by
  have a : Small p q hr 0 N T := ⟨fun i => by rw [Pi.zero_apply,zeroCost]; norm_num,
    fun i => (n i).trans u,b⟩
  obtain ⟨X,h,e⟩ := solve _ _ _ _ _ _ a
  have z : Stationary N T X := fun i => by
    simpa [step] using congrFun e.symm i
  exact ⟨X,fun i => (z i).symm ▸
    (move_cost _ _ hr (p i) (N i) (joins b h)).trans (n i),z⟩

lemma perturb (n : Rows p (Sum.elim p q) hr d N) (u : d ≤ 1/8)
    (v : Rows p (Sum.elim p q) hr K U) (b : Rows q q hr (1/2) T)
    (a : Rows p q hr (1/2) X) (f : Stationary (N+U) T X)
    (g : Rows p q hr (1/2) Z) (j : Stationary N T Z)
    (e : 0 ≤ ε) (c : Rows p q hr ε (X-Z)) :
    Rows p q hr (K + ε/4) (X-Z) := by
  intro i
  have hv := joins b a
  have o := fun y => (row_norm _ _ _ _ hv y).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have r : subst ((N+U) i) (Sum.elim X T) =
      subst (N i) (Sum.elim X T) + subst (U i) (Sum.elim X T) :=
    map_add (action _ o) (N i) (U i)
  have t := difference _ _ _ (p i) (N i) hv (joins b g) e (delta p q hr e c T)
  rw [Pi.sub_apply,f i,j i,r,add_comm,add_sub_assoc]
  refine (addCost _ _ _).trans (add_le_add ((move_cost _ _ _ _ _ hv).trans (v i)) ?_)
  exact t.trans (by nlinarith [(n i).trans u])

end
end YMCS.ClassicalTail
