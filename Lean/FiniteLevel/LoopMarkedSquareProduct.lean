import LoopMarkedSquareExp
/-!
# Multiplicative squarefree moments of the exponential of a linear form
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open NormedSpace
namespace Square
variable (U V : Finset (Fin n)) (i : Fin n) (a : ℂ) (F : Series (Fin n))

lemma key_empty (n : ℕ) : key (∅ : Finset (Fin n)) = 0 := by simp [key]

theorem linear (c : Fin n → ℂ) :
    entry (key U) (exp (∑ i ∈ V, letter i (c i))) =
      if U ⊆ V then ∏ i ∈ U, c i else 0 := by
  induction V using Finset.induction_on generalizing U with
  | empty =>
    rw [sum_empty,NormedSpace.exp_zero,show (1 : Series (Fin n)) = atom 0 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],readAtom]
    by_cases h : U = ∅
    · simp [h,key_empty]
    have k : (0 : Fin n →₀ ℕ) ≠ key U := by
      rw [← key_empty]
      exact fun e => h (key_unique e.symm)
    simp [h,k]
  | @insert i V k ih =>
    rw [sum_insert k,NormedSpace.exp_add,act,ih,ih]
    by_cases h : i ∈ U
    · have y : ¬ U ⊆ V := fun e => k (e h)
      have g : U ⊆ insert i V ↔ U.erase i ⊆ V := by
        constructor
        · intro j r hr
          exact (mem_insert.mp (j (mem_of_mem_erase hr))).resolve_left (mem_erase.mp hr).1
        intro j r hr
        by_cases e : r = i
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (j (mem_erase.mpr ⟨e,hr⟩))
      rw [if_pos h,if_neg y,zero_add,← mul_prod_erase U c h]
      simp only [g]
      split <;> simp
    have g : U ⊆ insert i V ↔ U ⊆ V := by
      refine ⟨fun e j hj => ?_,fun e j hj => mem_insert_of_mem (e hj)⟩
      exact (mem_insert.mp (e hj)).resolve_left (fun p => h (p ▸ hj))
    simp only [if_neg h,add_zero,g]

#print axioms linear
end Square
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

