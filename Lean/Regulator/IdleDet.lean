import RetainedLayers
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable {D : Kernel N}

def pad (D X : Kernel N) := 1 + D*(X-1)

lemma Cycle.restrict (e : Cycle P S m) (d : Cut D) (w : Commute D S) (c : Commute D P) :
    Cycle P (D*S) m := by
  have y : Cycle P 0 m := by
    refine ⟨e.pos,?_,fun i _ n => ?_,?_⟩
    · rw [zero_pow e.pos.ne',mul_zero,zero_mul]
    · rw [zero_pow n,mul_zero,zero_mul]
    · rw [mul_zero,zero_pow e.pos.ne']
  have u := e.combine y d.idem w (Commute.zero_right _) c
  rw [choose,zero_mul,add_zero,← w.eq] at u
  exact u

lemma Cut.repeat_mul (d : Cut D) (w : Commute D S) (hm : 0 < m) :
    (D*S)^m = D*S^m := by
  rw [w.mul_pow]
  suffices D^m = D by rw [this]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with a|b
    · rw [a,pow_one]
    · rw [pow_succ,ih b,d.idem]

lemma Cycle.pad_det (e : Cycle P S m) (p : Cut P) (d : Cut D)
    (w : Commute D S) (c : Commute D P) (a : Commute P A) :
    (pad D (1-S+P*A)).det = (1+(D*P)*(A-S^m)).det := by
  have x := (e.restrict d w c).open_det p (c.symm.mul_right a)
  rw [d.repeat_mul w e.pos,← mul_sub,← mul_assoc P D (A-S^m),c.eq.symm] at x
  have t : pad D (1-S+P*A) = 1-D*S+P*(D*A) := by
    rw [pad,mul_sub,mul_add,mul_sub,mul_one,← mul_assoc,c.eq,mul_assoc]
    abel
  rw [t,x]
end
end YMCS.Torus.WilsonFree.Layers
