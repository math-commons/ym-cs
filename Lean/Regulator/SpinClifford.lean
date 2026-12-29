import SeamTranslation

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

def spin (N : Shape) (D : Matrix Spin Spin ℂ) : Kernel N := Matrix.of fun a b =>
  if a.1 = b.1 ∧ a.2.1 = b.2.1 then D a.2.2 b.2.2 else 0

lemma spin_mul (N : Shape) (D E : Matrix Spin Spin ℂ) :
    spin N D * spin N E = spin N (D * E) := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  by_cases h : x = y ∧ c = d
  · obtain ⟨rfl,rfl⟩ := h
    simp [spin,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]
  · simp [spin,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]

lemma spin_star (N : Shape) (D : Matrix Spin Spin ℂ) :
    star (spin N D) = spin N (star D) := by
  ext a b
  simp [spin,eq_comm,apply_ite (starRingEnd ℂ)]

lemma spin_one (N : Shape) : spin N 1 = 1 := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  simp [spin,one_apply,ite_and]

lemma spin_neg (N : Shape) (D : Matrix Spin Spin ℂ) : spin N (-D) = -spin N D := by
  ext a b
  by_cases h : a.1 = b.1 ∧ a.2.1 = b.2.1 <;> simp [spin,h]

lemma spin_comm (N : Shape) (D : Matrix Spin Spin ℂ) (i : Axis) :
    Commute (trans N i) (spin N D) := by
  show trans N i * spin N D = _
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  rw [left]
  rw [mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · simp [spin,move,trans,ite_mul,mul_ite,ite_and,mul_comm]
  · intro z _ e
    simp [spin,Ne.symm e]
  · simp

def G (N : Shape) (i : Axis) := spin N (gamma i)

lemma gamma_star (i : Axis) : star (gamma i) = gamma i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [gamma]

lemma gamma_sq (i : Axis) : gamma i * gamma i = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [gamma,one_apply,Complex.I_mul_I]

lemma gamma_pair (i j : Axis) (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    simp [gamma]

lemma G_star (N : Shape) (i : Axis) : star (G N i) = G N i := by
  rw [G,spin_star,gamma_star]

lemma G_sq (N : Shape) (i : Axis) : G N i * G N i = 1 := by
  rw [G,spin_mul,gamma_sq,spin_one]

lemma G_pair (N : Shape) (i j : Axis) (h : i ≠ j) :
    G N i * G N j = -(G N j * G N i) := by
  rw [G,G,spin_mul,spin_mul,gamma_pair i j h,spin_neg]

end
end YMCS.Torus.WilsonFree
