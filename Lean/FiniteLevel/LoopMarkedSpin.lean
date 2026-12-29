import LoopMarkedCasimir

/-!
# Physical SU(2) representatives of the two signed color permutations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open scoped ComplexConjugate
open Matrix Prediction

lemma member {Q : Block} (h : QuaternionForm Q) (d : Q.det = 1) : Q ∈ SU := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,d⟩
  rw [star_eq_conjTranspose,quaternion_adjugate h,mul_adjugate,d,one_smul]

def halfturn (a : Axis) : SU := ⟨generator a, by
  apply member
  · unfold QuaternionForm
    simp [generator,Colour.lie,algebra]
    ring
  rw [generator,Colour.measure,EuclideanSpace.norm_sq_eq]
  simp [unit]⟩

def wheel : SU :=
  ⟨!![(1+Complex.I)/2, (1+Complex.I)/2;
      (-1+Complex.I)/2, (1-Complex.I)/2], by
    apply member
    · unfold QuaternionForm
      simp [map_ofNat]
      constructor <;> ring
    rw [det_fin_two]
    simp
    ring_nf
    simp [Complex.I_sq]
    norm_num⟩

lemma intertwining (g : SU) (x y : T) (h : g.val * Colour.lie x = Colour.lie y * g.val) :
    Colour.adjoint g x = y := by
  change Colour.turn g x = y
  apply Colour.faithful
  rw [Colour.represent,h,mul_assoc,YMCS.Torus.mul_inv,mul_one]

set_option maxHeartbeats 850000 in
lemma turn_generator (a b : Axis) :
    Colour.adjoint (halfturn a) (unit b) = if b=a then unit b else -(unit b) := by
  apply intertwining
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [show (⟨2,by decide⟩ : Axis) = 2 by rfl,halfturn,generator,Colour.lie,algebra,unit,mul_apply,Fin.sum_univ_two,
      Ne.symm (show (2:Axis) ≠ 0 by decide),Ne.symm (show (2:Axis) ≠ 1 by decide),
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]

set_option maxHeartbeats 550000 in
lemma cycle_generator (b : Axis) :
    Colour.adjoint wheel (unit b) = unit (b+1) := by
  apply intertwining
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [show (⟨2,by decide⟩ : Axis) = 2 by rfl,wheel,Colour.lie,algebra,unit,mul_apply,Fin.sum_univ_two,
      show (2:Axis) + 1 = 0 by decide,show (1:Axis) + 1 = 2 by decide,
      Ne.symm (show (2:Axis) ≠ 0 by decide),Ne.symm (show (2:Axis) ≠ 1 by decide),
      show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

#print axioms member
#print axioms intertwining
#print axioms turn_generator
#print axioms cycle_generator
end YMCS.Torus.WilsonLoop.Marked.Ball

