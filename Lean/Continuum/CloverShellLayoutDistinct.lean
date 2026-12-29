import CloverShellLayoutRepeat
/-! The direct copies are pairwise disjoint at the chosen witness sites, for any cell width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {e : Axis}

lemma board_length (r : ℕ) (h : 0 < i) (e : Axis) :
    (board r i e).val = span r i := by
  have a : 1 ≤ span r i := (show 1 ≤ 2*(r+1) by omega).trans (span_large r h)
  fin_cases e <;> simp [board,dim,Torus.Bridge.Chart.length,max_eq_right a]

lemma repeat_inj (r : ℕ) (h : 0 < i) :
    Function.Injective (repeatSite (i:=i) r (board r i)) := by
  intro x y z
  funext e
  have a := congrArg ZMod.val (congrFun z e)
  have q (u : Fin i) : span r u.val < (board r i e).val := by
    rw [board_length _ h]
    unfold span
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  simp only [repeat_axis,ZMod.val_natCast,Nat.mod_eq_of_lt (q _)] at a
  unfold span at a
  exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r+1) a; omega)

end Unpaired

end YMCS.Marked.Shell
end
