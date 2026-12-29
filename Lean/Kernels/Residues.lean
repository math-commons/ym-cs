import Spatial
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}

def ratio (n l : ℕ+) : YM.Lattice.Ratio n (n*l) := ⟨l,rfl⟩
open YM.Lattice (wrap step Cover)

lemma commute (h : Fits M n) (l : ℕ+) (X : Big n) :
    proj (bigger l h) ((ratio n l).embed X) = start l (proj h X) := by
  let v : Cover := fun i => ↑(X i).val
  have e : wrap n v = X := by
    funext i
    change (↑((X i).val : ℤ) : ZMod n.val) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← e,YM.Lattice.Ratio.embed_wrap]
  funext i
  rw [project,start, project]
  change ZMod.castHom _ (ZMod (l.val * (M i).val)) (↑(l.val • v i.succ) : ZMod (n*l).val) =
    ↑(l.val * (ZMod.castHom _ (ZMod (M i).val) (↑(v i.succ) : ZMod n.val)).val)
  rw [map_intCast, map_intCast, nsmul_eq_mul]
  simp only [v,Int.cast_mul,Int.cast_natCast, ZMod.val_natCast]
  rw [scale, Nat.cast_mul]

variable (h : Fits M n) (l : ℕ+)

def place (x : Site M) (z : Big (n*l)) (p : Fiber h x × Fin l.val) :
    Fiber (bigger l h) (start l x + proj (bigger l h) z) :=
  ⟨z + (ratio n l).embed p.1.val + p.2.val • YM.Lattice.step 0, by
    rw [map_add, map_add, commute h, p.1.property, map_nsmul, time, smul_zero,add_zero,add_comm]⟩

def uniform (x : Site M) (z : Big (n*l)) :
    Fiber h x × Fin l.val ≃ Fiber (bigger l h) (start l x + proj (bigger l h) z) :=
  Equiv.ofBijective (place h l x z) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,equal_size,equal_size,magnify,mul_comm]⟩
    rintro ⟨X,i⟩ ⟨Y,j⟩ e
    have eq := congrArg Subtype.val e
    change z + (ratio n l).embed X.val + i.val • YM.Lattice.step 0 =
      z + (ratio n l).embed Y.val + j.val • YM.Lattice.step 0 at eq
    have t := congrArg (ratio n l).residue eq
    have s : (ratio n l).residue (YM.Lattice.step 0) = YM.Lattice.step 0 := by
      rw [← YM.Lattice.wrap_step (n*l), YM.Lattice.Ratio.residue_wrap, YM.Lattice.wrap_step]
    simp only [map_add, YM.Lattice.Ratio.residue_embed,add_zero,map_nsmul,s,add_right_inj] at t
    have w := congrFun t 0
    simp only [Pi.smul_apply,YM.Lattice.step_apply,ite_true,nsmul_eq_mul,mul_one] at w
    change (i.val : ZMod l.val) = (j.val : ZMod l.val) at w
    have w' := congrArg (@ZMod.val l.val) w
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at w'
    obtain rfl := Fin.ext w'
    exact Prod.ext (Subtype.ext ((ratio n l).embed_injective
      (add_left_cancel (add_right_cancel eq)))) rfl)

lemma avg_pair {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι × κ → ℝ) :
    avg u = avg (fun i => avg (fun j => u (i,j))) := by
  rw [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [avg, ← mul_sum]
  ring

lemma avg_swap {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → κ → ℝ) :
    avg (fun i => avg (u i)) = avg (fun j => avg (fun i => u i j)) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]; ring

lemma along (x : Site M) (z : Big (n*l)) (g : Big (n*l) → ℝ) :
    avg (fun X : Fiber h x => avg (fun t : Fin l.val =>
      g (z + (ratio n l).embed X.val + t.val • YM.Lattice.step 0))) =
      reduce (bigger l h) g (start l x + proj (bigger l h) z) := by
  unfold reduce
  let u := fun p : Fiber h x × Fin l.val => g (uniform h l x z p).val
  exact (avg_pair u).symm.trans (avg_equiv (uniform h l x z) _ _ (fun _ => rfl))

end YMCS.Descent
