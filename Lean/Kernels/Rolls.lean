import Residues
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}

open YM.Lattice (wrap Cover box box_test)
abbrev Digit (l : ℕ+) := Axis → Fin l.val
abbrev Rest (l : ℕ+) := Fin l.val × Fin l.val × Fin l.val
abbrev Roll (l : ℕ+) := Fin 4 → ↥(box (l.val/2))
abbrev Draw (l : ℕ+) := (Seeds l × Rest l) × Fin l.val

def digit (o : Odd l.val) : (Fin l.val × Digit l) ≃ ↥(box (l.val/2)) := by
  let m := l.val/2
  have k : l.val = 2*m+1 := by unfold m; obtain ⟨a,e⟩ := o; omega
  let v (a : Fin l.val) : ℤ := a.val - (m:ℤ)
  let u (a : ↥(box (l.val/2))) (i : YM.Axis) : Fin l.val :=
    ⟨(a.val i + (m : ℤ)).toNat, by
      obtain ⟨_,b⟩ := box_test.mp a.property
      have : a.val i ≤ (m:ℤ) := b i
      omega⟩
  have uv (a : ↥(box (l.val/2))) (i : YM.Axis) : v (u a i) = a.val i := by
    have : -(m:ℤ) ≤ a.val i := (box_test.mp a.property).1 i
    dsimp [u,v]; omega
  refine ⟨fun p => ⟨fun i => v (Fin.cons (α := fun _ : Fin 4 => Fin l.val) p.1 p.2 i),box_test.mpr ?_⟩,
    fun a => (u a 0,fun i => u a i.succ), ?_, ?_⟩
  · have t (a : Fin l.val) : -(m:ℤ) ≤ v a ∧ v a ≤ m := by unfold v; omega
    exact ⟨fun _ => (t _).1,fun _ => (t _).2⟩
  · rintro ⟨a,b⟩
    apply Prod.ext
    · apply Fin.ext; simp [u,v]
    · funext i; apply Fin.ext; simp [u,v]
  · intro a
    apply Subtype.ext
    funext i
    cases i using Fin.cases
    · exact uv a 0
    · rename_i i
      exact uv a i.succ

def reflect (l : ℕ+) : ↥(box (l.val/2)) ≃ ↥(box (l.val/2)) := by
  let r (x : ↥(box (l.val/2))) : ↥(box (l.val/2)) :=
    ⟨-x.val, box_test.mpr (by
      obtain ⟨a,b⟩ := box_test.mp x.property
      exact ⟨fun i => neg_le_neg (b i), fun i => neg_le.mp (a i)⟩)⟩
  exact ⟨r,r,fun _ => Subtype.ext (neg_neg _),fun _ => Subtype.ext (neg_neg _)⟩

def power (o : Odd l.val) : Draw l ≃ Roll l :=
  let a := digit o
  let b := a.trans (reflect l)
  { toFun := fun p =>
      ![a (p.2,p.1.1.1),a (p.1.2.1,p.1.1.2.1),b (p.1.2.2.1,p.1.1.2.2.1),
        b (p.1.2.2.2,p.1.1.2.2.2)]
    invFun := fun q =>
      ((((a.symm (q 0)).2,(a.symm (q 1)).2,(b.symm (q 2)).2,(b.symm (q 3)).2),
        (a.symm (q 1)).1,(b.symm (q 2)).1,(b.symm (q 3)).1),(a.symm (q 0)).1)
    left_inv := by intro p; simp
    right_inv := by intro q; funext i; fin_cases i <;> simp }

def rollSum (o : Odd l.val) (p : Draw l) : Cover := ∑ i, (power o p i).val

lemma rollFormula (o : Odd l.val) (p : Draw l) : rollSum o p =
    (digit o (p.2,p.1.1.1)).val + (digit o (p.1.2.1,p.1.1.2.1)).val -
    (digit o (p.1.2.2.1,p.1.1.2.2.1)).val - (digit o (p.1.2.2.2,p.1.1.2.2.2)).val := by
  unfold rollSum
  rw [Fin.sum_univ_four]
  simp only [sub_eq_add_neg]
  rfl

lemma digit_space (o : Odd l.val) (p : Fin l.val × Digit l) (i : Axis) :
    (digit o p).val i.succ = ↑(p.2 i).val - (↑(l.val/2 : ℕ) : ℤ) := rfl
lemma digit_time (o : Odd l.val) (p : Fin l.val × Digit l) :
    (digit o p).val 0 = ↑p.1.val - (↑(l.val/2 : ℕ) : ℤ) := rfl
lemma timeShift (o : Odd l.val) (r : Seeds l × Rest l) (t : Fin l.val) :
    rollSum o (r,t) = rollSum o (r,⟨0,l.property⟩) + t.val • YM.Lattice.step 0 := by
  funext i
  rw [rollFormula,rollFormula]
  cases i using Fin.cases
  · simp only [Pi.add_apply, Pi.sub_apply,Pi.smul_apply,digit_time,YM.Lattice.step_apply,
      ite_true,Nat.cast_zero]
    rw [nsmul_eq_mul,mul_one]; ring
  · simp [digit_space]

lemma axis_vec (a : Digit l) (i : Axis) :
    Wave.vec (Prediction.d M) a i = ↑(a i).val := by
  rw [Wave.vec,Finset.sum_apply, sum_eq_single i]
  · rw [Pi.smul_apply,Prediction.d,Pi.single_eq_same,nsmul_eq_mul,mul_one]
  · intro j _ ne
    rw [Pi.smul_apply,Prediction.d,Pi.single_eq_of_ne (Ne.symm ne), smul_zero]
  · simp

lemma spatialShift (h : Fits M n) (o : Odd l.val) (p : Draw l) :
    proj h (wrap n (rollSum o p)) = offset (Prediction.d M) (walks l p.1.1) := by
  rw [positions,Wave.four]
  have neg (a : Digit l) : Wave.vec (-Prediction.d M) a = -Wave.vec (Prediction.d M) a := by
    simp [Wave.vec, sum_neg_distrib]
  rw [neg,neg]
  funext i
  rw [project]
  change ZMod.castHom _ _ (↑(rollSum o p i.succ) : ZMod n.val) = _
  rw [map_intCast,rollFormula]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,digit_space,axis_vec,Int.cast_sub,
    Int.cast_add, Int.cast_natCast]
  ring

lemma rollAvg (P : YM.RG.Patch) (g : YM.Lattice.Cover → ℝ) :
    ∑ a, P.weight a * g a.val =
      avg (fun z : P.Rolls => g (∑ i, (z i).val)) := by
  simp only [YM.RG.Patch.weight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  rw [avg,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (P.addRoll z)]
  · rw [if_pos rfl]; rfl
  · exact fun a _ e => if_neg (Ne.symm e)
  · simp

end YMCS.Descent
