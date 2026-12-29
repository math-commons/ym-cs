import SpinSelect
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}


def gate (N : Shape) (i : Axis) := (1/2:ℂ) • (1-G N i)

lemma gate_twice (N : Shape) (i : Axis) : gate N i + gate N i = 1-G N i := by
  rw [gate,← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul]

lemma gate_projection (N : Shape) (i : Axis) : gate N i * gate N i = gate N i := by
  apply cancel_twice
  apply cancel_twice
  rw [← add_mul,← mul_add,gate_twice,mul_sub,mul_one,sub_mul,one_mul,G_sq]
  abel

lemma gate_star (N : Shape) (i : Axis) : star (gate N i) = gate N i := by
  apply cancel_twice
  rw [← star_add,gate_twice,star_sub,star_one,G_star]

lemma pass_gate (i : Axis) (m : Commute (G N i) A) : Commute (gate N i) A := by
  change gate N i * A = A * gate N i
  apply cancel_twice
  rw [← add_mul,← mul_add,gate_twice,sub_mul,mul_sub,one_mul,mul_one,m.eq]

lemma gate_trans (N : Shape) (i j : Axis) : Commute (gate N i) (trans N j) :=
  pass_gate i (spin_comm N (gamma i) j).symm

lemma gate_back (N : Shape) (i j : Axis) : Commute (gate N i) (star (trans N j)) :=
  (pass j (gate_trans N i j).symm).symm

lemma hop_eq (N : Shape) (i : Axis) :
    kernel (1 : Field N) i = choose (gate N i) (trans N i) (star (trans N i)) := by
  apply cancel_twice
  rw [split_hop,choose,add_add_add_comm _ (star (trans N i) * _),
    ← mul_add,← mul_add,sub_add_sub_comm,gate_twice,drift,odd]
  noncomm_ring
end
end YMCS.Torus.WilsonFree.Layers
