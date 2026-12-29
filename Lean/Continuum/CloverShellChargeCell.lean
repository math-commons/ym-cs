import CloverShellChargeEight
/-! Any large local clover energy forced by a nonzero probe replicates at distinct vertices of the aligned cube. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}

lemma anchor_apply (y : Axis → Fin i) (d : Axis) :
    anchor N y d = ((16*(y d).val:ℕ) : ZMod (N d).val) := by
  fin_cases d <;> simp [anchor,strideEight, -Nat.cast_mul] <;> rfl

lemma board_eq (i : ℕ) : board 7 i = board 1 (4*i) := by
  unfold board span
  rw [show 2*i*(7+1) = 2*(4*i)*(1+1) by omega]

lemma anchor_inj (h : 0 < i) : Function.Injective (anchor (i:=i) (board 7 i)) := by
  intro x y e
  funext d
  have a := congrArg ZMod.val (congrFun e d)
  have q (u : Fin i) : 16*u.val < (board 7 i d).val := by
    rw [board_eq,board_dim (by positivity)]
    omega
  simp only [anchor_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (q _)] at a
  exact Fin.ext (by omega)

def Hot (i : ℕ) (s : ℝ) (f : Probe) :=
  ∃ x : Site (board 7 i), ∀ U : Field (board 7 i), f.f (input U) ≠ 0 → s ≤ localHeat x U

set_option maxHeartbeats 500000 in
theorem hot_energy (h : 0 < i) (t : Hot i s f) (U : Field (board 7 i))
    (q : (fill 7 i f).f (input U) ≠ 0) : (i:ℝ)^3 * s ≤ energy U := by
  obtain ⟨x,b⟩ := t
  let V := board 7 i
  let u (y : Axis → Fin i) := x + anchor V y
  have v : (∑ y : Axis → Fin i, s) = (i:ℝ)^3*s := by simp [Axis]
  have w : Function.Injective u := fun _ _ e => anchor_inj h (add_left_cancel e)
  have l (y : Axis → Fin i) : s ≤ localHeat (u y) U := by
    have a := unroll U q (y 2).isLt
    have c := unroll _ a (y 0).isLt
    have e := b _ (unroll _ c (y 1).isLt)
    rw [slide_heat,slide_heat,slide_heat] at e
    change s ≤ localHeat (x + strideEight V 1 (y 1).val + strideEight V 0 (y 0).val +
      strideEight V 2 (y 2).val) U at e
    rw [add_assoc x,add_assoc x] at e
    exact e
  rw [← v]
  refine (sum_le_sum fun y _ => l y).trans ?_
  let R := fun x : Site V => localHeat x U
  change (∑ y, R (u y)) ≤ energy U
  rw [← sum_image w.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => local_nn i U)).trans_eq ?_
  simp only [localHeat,sum_plaquettes]

end Unpaired

end YMCS.Marked.Shell
end
