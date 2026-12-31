import ParityWickTrace
/-!
# Rank-one reduction of the trace of three forms

The second leg is a sum of squares. The third is the symmetrized
product of two lists of linear probes. This gives two contractions
for each pair of indices, each with coefficient four.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching.Wick
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open InnerProductSpace
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : ι → E) (U V : κ → E) (A : E →L[ℝ] E)

def squares : E →L[ℝ] E := ∑ i, rankOne ℝ (X i) (X i)

def pair : E →L[ℝ] E :=
  (2:ℝ)⁻¹ • ∑ i, (rankOne ℝ (U i) (V i) + rankOne ℝ (V i) (U i))

section
omit [FiniteDimensional ℝ E]

lemma squares_inner (x y : E) : ⟪x,squares X y⟫ = ∑ i, ⟪X i,x⟫ * ⟪X i,y⟫ := by
  simp only [squares,_root_.sum_apply,inner_sum,rankOne_apply,
    real_inner_smul_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x,mul_comm]

lemma pair_inner (x y : E) :
    ⟪x,pair U V y⟫ = 2⁻¹ * ∑ i, (⟪U i,x⟫ * ⟪V i,y⟫ + ⟪V i,x⟫ * ⟪U i,y⟫) := by
  simp only [pair,_root_.smul_apply,_root_.sum_apply,inner_sum,_root_.add_apply,
    rankOne_apply,inner_add_right,real_inner_smul_right]
  congr 1
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x,real_inner_comm x]; ring

lemma squares_symm : (squares X).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪squares X x,y⟫ = ⟪x,squares X y⟫
  rw [real_inner_comm,squares_inner,squares_inner]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma pair_symm : (pair U V).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪pair U V x,y⟫ = ⟪x,pair U V y⟫
  rw [real_inner_comm,pair_inner,pair_inner]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma pair_Q (x : E) : Q (pair U V) x = ∑ i, ⟪U i,x⟫ * ⟪V i,x⟫ := by
  rw [Q,pair_inner,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

end

lemma trace_squares :
    tr (A.comp (squares X)) = ∑ i, ⟪X i,A (X i)⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [tr_sum _ b]
  simp only [mode,ContinuousLinearMap.comp_apply,innerSL_apply_apply,squares,
    _root_.sum_apply,rankOne_apply,map_sum,map_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => b.sum_inner_mul_inner _ _

theorem trace_pairs :
    8 * tr (A.comp ((squares X).comp (pair U V))) =
      4 * ∑ i, ∑ j, (⟪U j,X i⟫ * ⟪V j,A (X i)⟫ + ⟪V j,X i⟫ * ⟪U j,A (X i)⟫) := by
  rw [show tr (A.comp ((squares X).comp (pair U V))) = tr (((pair U V).comp A).comp (squares X))
    from tr_cycle (pair U V) (A.comp (squares X)),trace_squares]
  simp only [ContinuousLinearMap.comp_apply,pair_inner,← Finset.mul_sum]
  ring

#print axioms squares_symm
#print axioms pair_symm
#print axioms pair_Q
#print axioms trace_squares
#print axioms trace_pairs
end YMCS.Curvature.Block.Matching.Wick
end
