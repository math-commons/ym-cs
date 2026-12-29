import Stride
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

lemma stride_trans (N : Shape) (i j : Axis) (n : ℕ) :
    Commute (trans N j) (stride N i n) := by
  rw [stride_eq,choose]
  have h := (gate_trans N i j).symm
  have t := trans_comm N j i
  exact ((t.pow_right n).mul_right h).add_right
    (((pass i t.symm).symm.pow_right n).mul_right ((Commute.one_right _).sub_right h))

lemma stride_spin (N : Shape) (i j : Axis) (n : ℕ) (h : i ≠ j) :
    star (stride N i n) * G N j = G N j * stride N i n := by
  have x : gate N i * G N j = G N j * (1-gate N i) := by
    apply cancel_twice
    rw [← add_mul,← mul_add,sub_add_sub_comm,gate_twice,sub_mul,G_pair _ _ _ h]
    noncomm_ring
  have y : (1-gate N i) * G N j = G N j * gate N i := by
    rw [sub_mul,one_mul,x,mul_sub,mul_one,sub_sub_cancel]
  have w : Commute (trans N i) (G N j) := spin_comm N (gamma j) i
  rw [stride_star,stride_eq,choose,choose,add_mul,mul_assoc,mul_assoc,x,y,
    ← mul_assoc,← mul_assoc,((pass i w).pow_left n).eq,(w.pow_left n).eq,
    mul_assoc,mul_assoc,add_comm,mul_add]

structure Pair (S H : Kernel N) : Prop where
  even : Commute S (H + star H)
  odd : star S * (H - star H) = (H - star H) * S

lemma both (p : Commute A B) : Commute (star B) (star A) := by
  have e := congrArg star p.eq
  rw [star_mul,star_mul] at e
  exact e

lemma stride_pair (N : Shape) {i j : Axis} (h : i ≠ j) (m n : ℕ) :
    Pair (stride N i m) (stride N j n) := by
  have p := stride_trans N i j m
  have q := pass j p
  constructor
  · rw [stride_sum]
    exact ((p.pow_left n).add_left (q.pow_left n)).symm
  · have v := both q
    rw [star_star] at v
    rw [stride_dif,← mul_assoc, (Commute.sub_right
      ((both p).pow_right n) (v.pow_right n)).eq,
      mul_assoc,stride_spin _ _ _ _ h,mul_assoc]
end
end YMCS.Torus.WilsonFree.Layers
