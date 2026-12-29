import LayerCycle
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

def flight (U : Field N) (i : Axis) : Kernel N :=
  Matrix.of fun a b => if a.2.2 = b.2.2 then shift U i a.1 b.1 a.2.1 b.2.1 else 0

lemma spin_entry (D : Matrix Spin Spin ℂ) (U : Field N) (i : Axis) (a b : State N) :
    (flight U i * spin N D) a b =
      shift U i a.1 b.1 a.2.1 b.2.1 * D a.2.2 b.2.2 := by
  obtain ⟨x,c,s⟩ := a
  obtain ⟨y,d,t⟩ := b
  simp [mul_apply,flight,spin,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]

lemma spin_front (D : Matrix Spin Spin ℂ) (U : Field N) (i : Axis) (a b : State N) :
    (spin N D * flight U i) a b =
      D a.2.2 b.2.2 * shift U i a.1 b.1 a.2.1 b.2.1 := by
  obtain ⟨x,c,s⟩ := a
  obtain ⟨y,d,t⟩ := b
  simp [mul_apply,flight,spin,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]

lemma flight_comm (U : Field N) (i j : Axis) : Commute (G N i) (flight U j) := by
  change spin N (gamma i)*flight U j = flight U j*spin N (gamma i)
  ext a b
  rw [spin_entry,spin_front,mul_comm]

lemma flight_back (U : Field N) (i j : Axis) : Commute (G N i) (star (flight U j)) := by
  have h := (both (flight_comm U i j)).symm
  rwa [G_star] at h

lemma spin_return (U : Field N) (i : Axis) (a b : State N) :
    (star (flight U i) * G N i) a b =
      star (shift U i b.1 a.1 b.2.1 a.2.1) * gamma i a.2.2 b.2.2 := by
  have t := congrArg star (spin_front (gamma i) U i b a)
  have e : star (gamma i b.2.2 a.2.2) = gamma i a.2.2 b.2.2 :=
    congrArg (fun D => D a.2.2 b.2.2) (gamma_star i)
  rw [← G_star N i,← star_mul,star_eq_conjTranspose,conjTranspose_apply,G,t,star_mul,e]
end
end YMCS.Torus.WilsonFree.Layers
