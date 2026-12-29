import SpinClifford

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}


def dif (N : Shape) (i : Axis) := 1 - trans N i
def lap (N : Shape) (i : Axis) := star (dif N i) * dif N i
def odd (N : Shape) (i : Axis) := trans N i - star (trans N i)
def drift (N : Shape) (i : Axis) := odd N i * G N i

lemma pass {X : Kernel N} (i : Axis) (h : Commute (trans N i) X) :
    Commute (star (trans N i)) X := by
  obtain ⟨e,f⟩ := trans_unitary N i
  show _ * _ = _ * _
  calc
    _ = star (trans N i) * X * (trans N i * star (trans N i)) := by rw [f,mul_one]
    _ = _ := by rw [← mul_assoc,mul_assoc _ X,← h.eq,← mul_assoc,e,one_mul]

lemma pass_odd {X : Kernel N} (i : Axis) (h : Commute (trans N i) X) :
    Commute (odd N i) X := h.sub_left (pass i h)

lemma pass_lap {X : Kernel N} (i : Axis) (h : Commute (trans N i) X) :
    Commute (lap N i) X := by
  rw [lap,dif,star_sub,star_one]
  exact ((Commute.one_left X).sub_left (pass i h)).mul_left ((Commute.one_left X).sub_left h)

lemma comm_lap (N : Shape) (i j : Axis) : Commute (lap N i) (lap N j) :=
  pass_lap i (pass_lap j (trans_comm N j i)).symm

lemma comm_drift (N : Shape) (i j : Axis) : Commute (lap N i) (drift N j) :=
  pass_lap i (((pass_odd j (trans_comm N j i)).symm).mul_right (spin_comm N _ i))

lemma rearrange {A B C D : Kernel N} (h : Commute B C) : A * B * (C * D) = A * C * (B * D) := by
  rw [← mul_assoc,mul_assoc A,h.eq,← mul_assoc,mul_assoc]

lemma odd_G (N : Shape) (i j : Axis) : Commute (G N i) (odd N j) :=
  (pass_odd j (spin_comm N (gamma i) j)).symm

lemma drift_pair (N : Shape) (i j : Axis) (h : i ≠ j) :
    drift N i * drift N j = -(drift N j * drift N i) := by
  rw [drift,drift,rearrange (odd_G N i j),
    rearrange (odd_G N j i),G_pair N i j h,mul_neg,
    (pass_odd i (pass_odd j (trans_comm N j i)).symm).eq]

lemma star_lap (N : Shape) (i : Axis) : star (lap N i) = lap N i := by
  rw [lap,star_mul,star_star]

lemma star_drift (N : Shape) (i : Axis) : star (drift N i) = -drift N i := by
  have h : star (odd N i) = -odd N i := by rw [odd,star_sub,star_star,neg_sub]
  rw [drift,star_mul,G_star,h,mul_neg,(odd_G N i i).eq]

lemma lap_eq (N : Shape) (i : Axis) :
    lap N i = 1 + 1 - (trans N i + star (trans N i)) := by
  rw [lap,dif,star_sub,star_one,sub_mul,mul_sub,mul_sub,(trans_unitary N i).1]
  noncomm_ring

lemma drift_square (N : Shape) (i : Axis) :
    lap N i * lap N i - drift N i * drift N i = (4 : ℕ) • lap N i := by
  rw [drift,rearrange (odd_G N i i),G_sq,mul_one,lap_eq,odd]
  generalize h : trans N i = T
  have hT := trans_unitary N i
  rw [h] at hT
  calc
    _ = (4 : ℕ) • (1+1-(T+star T)) + ((2 : ℕ) • (T*star T + star T*T - (1+1))) := by
      noncomm_ring
    _ = _ := by rw [hT.1,hT.2,sub_self,smul_zero,add_zero]


end
end YMCS.Torus.WilsonFree
