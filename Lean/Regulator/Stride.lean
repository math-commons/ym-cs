import SpinGate
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}


def stride (N : Shape) (i : Axis) (n : ℕ) := (kernel (1 : Field N) i)^n

lemma stride_eq (N : Shape) (i : Axis) (n : ℕ) : stride N i n =
    choose (gate N i) (trans N i ^ n) (star (trans N i) ^ n) := by
  rw [stride,hop_eq,select_pow (gate_projection _ _) (gate_trans _ _ _) (gate_back _ _ _)]

lemma stride_star (N : Shape) (i : Axis) (n : ℕ) : star (stride N i n) =
    choose (gate N i) (star (trans N i) ^ n) (trans N i ^ n) := by
  rw [stride_eq,select_star (gate_star N i),star_pow,star_pow,star_star]
  · rw [star_pow]
    exact (gate_back N i i).pow_right n
  · rw [star_pow,star_star]
    exact (gate_trans N i i).pow_right n

lemma stride_unit (N : Shape) (i : Axis) (n : ℕ) : star (stride N i n) * stride N i n = 1 := by
  have p : trans N i ^ n ∈ unitary (Kernel N) := pow_mem (trans_unitary N i) n
  obtain ⟨a,b⟩ := p
  rw [star_pow] at a b
  rw [stride_star,stride_eq,select_mul (gate_projection _ _)
    ((gate_trans _ _ _).pow_right n) ((gate_back _ _ _).pow_right n),a,b]
  simp [choose]

lemma stride_sum (N : Shape) (i : Axis) (n : ℕ) :
    stride N i n + star (stride N i n) = trans N i ^ n + star (trans N i) ^ n := by
  rw [stride_star,stride_eq,choose,choose]
  noncomm_ring

lemma stride_dif (N : Shape) (i : Axis) (n : ℕ) :
    stride N i n - star (stride N i n) =
      (star (trans N i)^n - trans N i^n)*G N i := by
  rw [stride_star,stride_eq,choose,choose,
    show G N i = 1-(gate N i+gate N i) by rw [gate_twice,sub_sub_cancel]]
  noncomm_ring
end
end YMCS.Torus.WilsonFree.Layers
