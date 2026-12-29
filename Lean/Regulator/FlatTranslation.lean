import BlockCancellation
import SeamTranslation
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Index (N : Shape) := Site N × Color
abbrev Space (N : Shape) := Matrix (Index N) (Index N) ℂ
def T (U : Field N) (i : Axis) : Space N :=
  Matrix.of fun a b => shift U i a.1 b.1 a.2 b.2

def slot (A : Space N) (x y : Site N) : Block := Matrix.of fun c d => A (x,c) (y,d)

lemma slot_ext {A B : Space N} (h : ∀ x y, slot A x y = slot B x y) : A = B := by
  ext ⟨x,c⟩ ⟨y,d⟩
  exact congrFun (congrFun (h x y) c) d

lemma slot_id (x y : Site N) : slot 1 x y = if x = y then 1 else 0 := by
  ext c d
  by_cases h : x = y <;> simp [slot,one_apply,h]

lemma slot_T (U : Field N) (i : Axis) (x y : Site N) :
    slot (T U i) x y = channel U i x y := by
  ext c d
  rw [channel_entry]; rfl

lemma slot_star (A : Space N) (x y : Site N) : slot (star A) x y = (slot A y x)ᴴ := rfl

lemma line (U : Field N) (i : Axis) (A : Space N) (x y : Site N) :
    slot (T U i * A) x y = seam x i • ((U (x,i)).val * slot A (step x i) y) := by
  ext c d
  simp only [slot,of_apply,mul_apply,Fintype.sum_prod_type,T,shift,ite_mul,zero_mul,
    Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (step x i)]
  · simp [mul_add,mul_assoc]
  · intro z _ h
    simp [Ne.symm h]
  · simp

lemma unit (U : Field N) (i : Axis) : T U i ∈ unitary (Space N) := by
  have e : T U i * star (T U i) = 1 := by
    apply slot_ext
    intro x y
    rw [line,slot_star,slot_T,channel,slot_id]
    have p : step y i = step x i ↔ y = x := add_left_inj _
    simp only [p]
    by_cases j : x = y
    · subst y
      simp only [if_true,conjTranspose_smul,WilsonFree.sign_star,Matrix.mul_smul,smul_smul,
        WilsonFree.sign_sq,one_smul]
      exact mul_inv _
    · simp [j,Ne.symm j]
  exact ⟨mul_eq_one_comm.mp e,e⟩
end
end YMCS.Torus.WilsonFlat
