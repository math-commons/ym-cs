import CloverTime
/-! The Wilson link patch determines all clovers supported away from the cut. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

def fill (p : Interior N r) : Field N := fun a =>
  let x := a.1
  let b : Base N := (x 0,x 1)
  Fin.lastCases (if h : (x 2).val < r then p.2 ⟨_,h⟩ b else 1)
    (fun j => if h : (x 2).val < r+1 then p.1 ⟨_,h⟩ (b,j) else 1) a.2

lemma fill_cont : Continuous (fill (N := N) (r := r)) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  cases i using Fin.lastCases <;>
    simp only [fill,Fin.lastCases_last,Fin.lastCases_castSucc] <;>
    split <;> fun_prop

variable (e : (N 2).val = r+1+r+1)

lemma point_at (x : Site N) (j : Fin (r+1+r+1)) (q : j.val = (x 2).val) :
    point e ((x 0,x 1),j) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  change clock e j = x 2
  apply ZMod.val_injective
  exact (clock_val e j).trans q

lemma fill_slice (U : Field N) (x : Site N) (i : Axis) (h : (x 2).val < r) :
    fill (early e U) (x,i) = U (x,i) := by
  cases i using Fin.lastCases
  · simp only [fill,Fin.lastCases_last,dif_pos h]
    change U (point e ((x 0,x 1),topBond r ⟨_,h⟩),2) = U (x,2)
    rw [point_at e x _ rfl]
  rename_i j
  have h' : (x 2).val < r+1 := by omega
  simp only [fill,Fin.lastCases_castSucc,dif_pos h']
  change U (point e ((x 0,x 1),top r ⟨_,h'⟩),j.castSucc) = U (x,j.castSucc)
  rw [point_at e x _ rfl]

def margin (r l : ℕ) (x : Site N) := l ≤ (x 2).val ∧ (x 2).val+l < r

include e in
lemma shift_margin {l : ℕ} {x : Site N} (h : margin r (l+1) x) (i : Axis) (s : Bool) :
    margin r l (moveTo x i s) := by
  unfold margin at *
  by_cases d : i = 2
  · subst i
    have a : (x 2).val + 1 < (N 2).val := by omega
    have b : x 2 - 1 = ↑((x 2).val - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,Nat.cast_one]
    cases s
    · simp [moveTo,step,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt a]
      omega
    simp [moveTo,b,ZMod.val_natCast_of_lt (show (x 2).val - 1 < (N 2).val by omega)]
    omega
  cases s <;> simp [moveTo,step,Pi.single_eq_of_ne (Ne.symm d)] <;> omega

lemma link_same (U : Field N) {x : Site N} (h : margin r 1 x) (i : Axis) (s : Bool) :
    link (fill (early e U)) x i s = link U x i s := by
  cases s
  · exact fill_slice e U x i (by unfold margin at h; omega)
  exact congrArg Inv.inv (fill_slice e U (moveTo x i true) i (shift_margin e h i true).2)

lemma leaf_same (U : Field N) {x : Site N} (h : margin r 2 x) (i j : Axis) (s t : Bool) :
    leaf (fill (early e U)) x i j s t = leaf U x i j s t := by
  have hx : margin r 1 x := by unfold margin at *; omega
  rw [oriented,oriented,loopAt,loopAt,link_same e U hx,link_same e U (shift_margin e h i s),
    link_same e U (shift_margin e h j t),link_same e U hx]

theorem local_Q (U : Field N) (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label)
    {x : Site N} (h : margin r 2 x) :
    Q a β k m p x (fill (early e U)) = Q a β k m p x U := by
  simp only [Q,Y,clover,leaf_same e U h]

end LinkRP

end YMCS.Marked
end
