import LevelMicroSmall
/-!
# A telescoping boundary count for incomplete periodic blocks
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
def offset (m : ℕ) (z : ZMod N) : ℕ := z.val % m
def startAt (m : ℕ) (z : ZMod N) := z - ↑(offset m z)
def height (m : ℕ) (z : ZMod N) : ℕ := z.val + offset m z
def cut (m : ℕ) (z : ZMod N) : ℕ := if startAt m z = startAt m (z+1) then 0 else 1

lemma val_step (z : ZMod N) : (z+1).val = (z.val + 1) % N := by
  conv_lhs =>
    rw [← Nat.cast_one (R:=ZMod N),← ZMod.natCast_zmod_val z,← Nat.cast_add, ZMod.val_natCast]

theorem boundary (hm : 0 < m) (wide : m ≤ N) (z : ZMod N) :
    m * cut m z + height m (z+1) ≤ 2 + height m z := by
  have p := z.val_lt
  have v := val_step z
  by_cases h : z.val+1 < N
  · rw [Nat.mod_eq_of_lt h] at v
    have r : offset m (z+1) = (offset m z+1)%m := by
      unfold offset
      rw [v,Nat.mod_add_mod]
    have b := Nat.mod_lt z.val hm
    change offset m z < m at b
    by_cases i : offset m z+1 < m
    · rw [Nat.mod_eq_of_lt i] at r
      have e : startAt m z = startAt m (z+1) := by
        rw [startAt,startAt,r,Nat.cast_add,Nat.cast_one]
        abel
      rw [cut,if_pos e,height,height,v,r]
      omega
    rw [show offset m z + 1 = m by omega,Nat.mod_self] at r
    rw [cut,height,height,r,v]
    split <;> simp <;> omega
  rw [show z.val+1=N by omega,Nat.mod_self] at v
  rw [cut,height,height,offset,v,Nat.zero_mod]
  split <;> simp
  omega

#print axioms boundary

end Micro

end YMCS.Level.PureGuard
