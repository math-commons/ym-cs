import LevelMicroBoundary
/-!
# One tree rotation inside each periodic block
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
def corner (m : ℕ) (x : Site M) : Site M := fun i => startAt m (x i)

def blocks (m : ℕ) (U : Field M) : Frames M := fun x =>
  Tent.frame U (corner m x) (m+1) x

lemma to_corner (hm : 0 < m) (x : Site M) : Tent.Close (corner m x) x m := by
  intro i
  rw [corner,startAt,sub_sub_cancel,ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rw [ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (Nat.mod_lt _ hm).le

lemma corner_step (ok : startAt m (x i) = startAt m (x i+1)) :
    corner m (Torus.step x i) = corner m x := by
  funext j
  by_cases e : i = j
  · subst j
    simpa [corner,Torus.step] using ok.symm
  simp [corner,Torus.step,e]

lemma block_step (ok : startAt m (x i) = startAt m (x i+1)) (U : Field M) :
    rotate (blocks m U) U (x,i) = rotate (Tent.frame U (corner m x) (m+1)) U (x,i) := by
  simp only [rotate,blocks,corner_step ok]

lemma diameter (u v : SU) : op.d u v ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [compact_unit,compact_unit]
  norm_num

def coeff (m : ℕ) := (6*((m+1:ℕ):ℝ)+1)^2 * √(exp (1*(6*((m+1:ℕ):ℝ)+3)))

theorem block_price (hm : 0 < m) (wide : ∀ i, 4*(m+1) ≤ (M i).val)
    (U : Field M) (x : Site M) (i : Axis) :
    op.d ((rotate (blocks m U) U) (x,i)) 1 ≤
      2*(cut m (x i):ℝ) + coeff m * √(Tent.charge U (corner m x) 1) := by
  by_cases ok : startAt m (x i) = startAt m (x i+1)
  · rw [cut,if_pos ok,Nat.cast_zero,mul_zero,zero_add,block_step ok]
    have p := Tent.interior (to_corner hm x) i wide (Nat.lt_succ_self _)
      (Real.sqrt_nonneg _) (Tent.neighborhood U (corner m x) (m+1) zero_lt_one)
    simpa only [Tent.cap,coeff,Real.sqrt_mul (exp_pos _).le,← mul_assoc] using p
  rw [cut,if_neg ok,Nat.cast_one,mul_one]
  exact (diameter _ _).trans (le_add_of_nonneg_right (by unfold coeff; positivity))

#print axioms block_price

end Micro

end YMCS.Level.PureGuard
