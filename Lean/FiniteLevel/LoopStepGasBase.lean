import LoopStepGasPrice
/-!
# Initial residual packet and the cost of deleting a scalar-normalized activity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

open Real
variable {ι : Type} {s : List ι} {P : ι → Piece E V κ}
  {a L : ℝ} {z : ι → ℂ} {f : Reading E V}

theorem Piece.drop_cost (A : Piece E V κ) {v : ℂ}
    (m : ‖A.scalar‖ ≤ 1) (h : ‖v‖ ≤ 1) : A.drop v ≤ 2 * ‖v‖ * A.cost := by
  have b : ‖-(v*A.scalar)‖ ≤ 1 := by
    rw [norm_neg,norm_mul]
    exact mul_le_one₀ h (norm_nonneg _) m
  have g := Complex.norm_exp_sub_one_le b
  rw [norm_neg,norm_mul] at g
  unfold Piece.drop Piece.cost
  linarith only [g,mul_nonneg (norm_nonneg v) A.size_nn]

theorem Bound.step_free (u : Bound a L f) (x : 0 ≤ L) (v : a ≤ 1)
    {A : Piece E V κ} (g : A.scalar = 0) (q : ℂ) :
    Bound a (L*Real.exp (‖q‖*A.size)) (A.step q f) := by
  rw [Piece.step,g,mul_zero,neg_zero,Complex.exp_zero,one_smul]
  intro B m
  refine ((u.add ((u.act x v A).smul q)) B m).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have y := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖q‖*A.size)) x
  linarith only [y]

theorem Bound.free (u : Bound a L f) (x : 0 ≤ L) (v : a ≤ 1)
    (g : ∀ i ∈ s, (P i).scalar = 0) (z : ι → ℂ) :
    Bound a (L * Real.exp (s.map fun i => ‖z i‖ * (P i).size).sum) (pack P z s f) := by
  induction s with
  | nil => simpa [pack] using u
  | cons i s ih =>
    have h := (ih (fun j w => g j (List.mem_cons_of_mem i w))).step_free
      (mul_nonneg x (exp_pos _).le) v (g i List.mem_cons_self) (z i)
    rw [List.map_cons,List.sum_cons,add_comm,Real.exp_add,← mul_assoc]
    exact h

theorem residual_init {s t : List ι}
    (u : Pool a L P z s f) (x : 0 ≤ L) (v : a ≤ 1)
    (g : ∀ i ∈ t, (P i).scalar = 0) :
    Pool a (L * Real.exp (t.map fun i => ‖z i‖ * (P i).size).sum) P z (t++s) f := by
  intro q h
  obtain ⟨t',s',rfl,r,w⟩ := List.sublist_append_iff.mp h
  rw [pack_append]
  have b := (u s' w).free x v (P:=P) (s:=t') (fun i y => g i (r.subset y)) z
  intro B m
  refine (b B m).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ x
  rw [Real.exp_le_exp]
  apply (r.map _).sum_le_sum
  intro y e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  exact mul_nonneg (norm_nonneg _) (P i).size_nn

end Gas

end Step

#print axioms Step.Gas.Piece.drop_cost
#print axioms Step.Gas.Bound.step_free
#print axioms Step.Gas.Bound.free
#print axioms Step.Gas.residual_init

end YMCS.Torus.WilsonLoop.Time
