import CellAxes
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

abbrev Point (N : Shape) := Site N × Color
def state (x : Point N) (s : Spin) : State N := (x.1,x.2,s)

def kick (b : Bool) (i : Axis) (z w : ℂ) : Two :=
  (z/2) • (1-change b (gamma i)) + (w/2) • (1+change b (gamma i))

def jump (U : Field N) (i : Axis) (x y : Point N) :=
  shift U i x.1 y.1 x.2 y.2

def fiber (b : Bool) (U : Field N) (x y : Point N) : Two :=
  (if x = y then (2:ℂ) else 0) • (1:Two) -
    ∑ i, kick b i (jump U i x y) (conj (jump U i y x))

lemma fiber_entry (U : Field N) (x y : Point N) (s t : Spin) :
    fiber false U x y s t = dirac U (state x s) (state y t) := by
  simp only [dirac,state,of_apply,fiber,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Prod.mk.injEq,Matrix.one_apply,← and_assoc]
  congr 1
  · rcases x with ⟨u,c⟩
    rcases y with ⟨v,d⟩
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  apply sum_congr rfl
  intro i _
  simp only [kick,change,Bool.false_eq_true,if_false,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,jump,hop,Complex.star_def,Matrix.sub_apply]
  ring

lemma kick_star (i : Axis) (z w : ℂ) :
    (kick false i z (conj w))ᴴ = kick true i w (conj z) := by
  have e : (gamma i)ᴴ = gamma i := gamma_star i
  simp [kick,change,conjTranspose_smul,e,add_comm,sub_eq_add_neg]

lemma fiber_star (U : Field N) (x y : Point N) :
    (fiber false U y x)ᴴ = fiber true U x y := by
  simp only [fiber,conjTranspose_sub,conjTranspose_sum,kick_star]
  by_cases h : x = y
  · subst y
    simp
  simp [h,Ne.symm h]

end Rigid

end
end YMCS.Torus
