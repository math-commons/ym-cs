import LayerStop
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {φ : Site N → ZMod l.val} {d : ZMod l.val}

lemma phase_nonzero {r : ℕ} (a : r < l.val) (b : r ≠ 0) :
    (r : ZMod l.val) ≠ 0 := by
  intro h
  have p := ZMod.val_natCast_of_lt a
  rw [h,ZMod.val_zero] at p
  exact b p.symm

lemma Advances.cycles (p : Advances φ 1 A) : Cycle (keep φ) A l.val := by
  refine ⟨l.property,p.seam,fun r a b => p.separate r (by rw [mul_one]; exact phase_nonzero a b),
    p.nil ?_⟩
  intro u
  exact ⟨(-u).val,ZMod.val_lt _,by rw [mul_one,ZMod.natCast_zmod_val,add_neg_cancel]⟩

lemma Advances.reverse_cycles (p : Advances φ 1 A) : Cycle (keep φ) (star A) l.val := by
  refine ⟨l.property,p.back.seam,fun r a b => p.back.separate r
    (by rw [mul_neg,mul_one,neg_ne_zero]; exact phase_nonzero a b),p.back.nil ?_⟩
  intro u
  exact ⟨u.val,ZMod.val_lt _,by rw [mul_neg,mul_one,ZMod.natCast_zmod_val,add_neg_cancel]⟩

lemma Cycle.combine (a : Cycle P A m) (b : Cycle P B m) (e : E*E = E)
    (x : Commute E A) (y : Commute E B) (z : Commute E P) :
    Cycle P (choose E A B) m := by
  have c := (Commute.one_left _).sub_left z
  refine ⟨a.pos,?_,?_,?_⟩
  · rw [select_pow e x y,choose,mul_add,add_mul,← mul_assoc,← mul_assoc,
      a.seam,b.seam,mul_assoc,mul_assoc,mul_assoc,mul_assoc,z.eq,c.eq]
  · intro r h n
    rw [select_pow e x y,choose,mul_add,add_mul]
    simp only [mul_assoc,z.eq,c.eq]
    simp only [← mul_assoc,a.separate r h n,b.separate r h n,zero_mul,zero_add]
  · have w := (Commute.one_right _).sub_right z
    have u : (1-P)*choose E A B = choose E ((1-P)*A) ((1-P)*B) := by
      rw [choose,choose,mul_add,mul_assoc,mul_assoc]
    rw [u,select_pow e (w.mul_right x) (w.mul_right y),a.stop,b.stop,choose,zero_mul,zero_mul,
      zero_add]
end
end YMCS.Torus.WilsonFree.Layers
