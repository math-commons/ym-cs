import StrideLower
import PathElimination
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

lemma run_mul (A B : Kernel N) (x : Vec N) : act (A*B) x = act A (act B x) := by
  rw [act,map_mul]
  rfl

lemma run_add (A B : Kernel N) (x : Vec N) : act (A+B) x = act A x + act B x := by
  rw [act,map_add]
  rfl

lemma run_sub (A B : Kernel N) (x : Vec N) : act (A-B) x = act A x - act B x := by
  rw [act,map_sub]
  rfl

lemma run_one (x : Vec N) : act 1 x = x := by rw [act,map_one]; rfl

lemma run_scale (u : ℝ) (A : Kernel N) (x : Vec N) : act (u • A) x = u • act A x := by
  unfold act
  rw [← Complex.coe_smul,map_smul,← Complex.coe_smul u
    (toEuclideanCLM (𝕜 := ℂ) (n := State N) A x)]
  rfl

lemma run_sum (z : ℕ → Kernel N) (m : ℕ) (x : Vec N) :
    act (∑ i ∈ range m, z i) x = ∑ i ∈ range m, act (z i) x := by
  induction m with
  | zero => simp [act]
  | succ m ih => rw [sum_range_succ,sum_range_succ,run_add,ih]

lemma run_isometry (s : star S*S = 1) (x : Vec N) : ‖act S x‖ = ‖x‖ := by
  have a := adjoint_sq x S
  rw [s,one_q] at a
  nlinarith only [a,norm_nonneg x,norm_nonneg (act S x)]

structure Cut (P : Kernel N) : Prop where
  idem : P*P = P
  self : star P = P

lemma Cut.other (p : Cut P) : Cut (1-P) := by
  constructor
  · rw [mul_sub,mul_one,sub_mul,one_mul,p.idem,sub_self,sub_zero]
  · rw [star_sub,star_one,p.self]

lemma Cut.drop (p : Cut P) : (1-P)*P = 0 := by rw [sub_mul,one_mul,p.idem,sub_self]
end
end YMCS.Torus.WilsonFree.Layers
