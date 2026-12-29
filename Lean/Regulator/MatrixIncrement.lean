import FrozenMatrix

open Filter Finset Topology
open scoped Classical
namespace YMCS.Jacobian
open SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
open ImplicitRows
variable {I J Y : Type} [Fintype I] [Fintype J]
    [PseudoMetricSpace Y] [Finite Y] (p : I → Y) (q : J → Y) {r d : ℝ} (h : 0 ≤ r)
  {N : I → Series (I ⊕ J)} {T : (I ⊕ J) → Series J}

variable {U : I → Series (I ⊕ J)} {X Z : I → Series J} {V : J → Series J} {ε : ℝ}

omit [Fintype I] [Fintype J] in
lemma row_add {K : Type} [Fintype K] (F G : Series K) (i : K) :
    row (F+G) i = row F i + row G i := by
  let b := fun F : Series K => (limit F (fun _ => ()) (le_refl (0:ℝ)) ()).1 i
  rw [row,row,row,← (b F).tsum_add (b G)]
  refine tsum_congr fun m => ?_
  rw [halfTerm,halfTerm,halfTerm,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : z.1 = i
  · simp only [halfPiece,a,if_true,halfWord,AbsoluteSeries.add,mul_add,atom_add]
  simp [halfPiece,a]

lemma matrix_add (b : Rows (Sum.elim p q) q h (1/2) T) :
    matrix (N+U) T = matrix N T + matrix U T := by
  ext i j
  change subst (row (N i+U i) (.inl j)) _ = _ + _
  rw [row_add]
  exact map_add (action _ (row_norm _ _ _ _ (twice p q h b))) _ _

theorem increment (a : Rows p (Sum.elim p q) h d N)
    (b : Rows p (Sum.elim p q) h ε U) (e : 0 ≤ ε) (small : 2*d ≤ 1/8)
    (t : Rows q q h (1/2) V) (s : Rows p q h (2*d) X) (z : Rows p q h (2*d) Z)
    (k : Rows p q h (2*ε) (X-Z)) :
    KernelRows.Rows (actual p q h)
      (matrix (N+U) (Sum.elim X V) - matrix N (Sum.elim Z V)) (2*ε) := by
  have f : Rows p q h (1/2) X := fun i => (s i).trans (by linarith)
  have g : Rows p q h (1/2) Z := fun i => (z i).trans (by linarith)
  have n := matrix_bound p q h b (joins t f)
  rw [matrix_add p q h (joins t f),add_comm,add_sub_assoc]
  refine KernelRows.mono (KernelRows.pair n
    (vary_matrix p q h a (joins t g) ?_ ?_ (by positivity : 0 ≤ 2*ε))) ?_
  · rintro (i|i)
    · exact Or.inr ((s i).trans (by linarith))
    exact Or.inl rfl
  · rintro (i|i)
    · exact k i
    simp only [Pi.sub_apply,Sum.elim_inr,sub_self,zeroCost]
    positivity
  nlinarith

end
end YMCS.Jacobian
