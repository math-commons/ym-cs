import LoopStepLogFloor
/-!
# Four elementary color rotations for a fixed repeated-edge word
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Word
open Charge

def j : SU := turnBy (q:=1) (by simp) (Real.pi/2)
def k : SU := turnBy (q:=Complex.I) (by simp) (Real.pi/2)

lemma j_eq : j.val = !![0,1;-1,0] := by
  simp [j,turnBy,unitRotation,-Complex.ofReal_cos,-Complex.ofReal_sin]

lemma k_eq : k.val = !![0,Complex.I;Complex.I,0] := by
  simp [k,turnBy,unitRotation,-Complex.ofReal_cos,-Complex.ofReal_sin]

lemma twirl (M : Block) :
    M + j.val*M*j.valᴴ + k.val*M*k.valᴴ + (j.val*k.val)*M*(j.val*k.val)ᴴ =
        (2*M.trace) • (1:Block) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.trace,Matrix.diag_apply,
      Matrix.conjTranspose_apply,Matrix.smul_apply,Fin.sum_univ_two] <;>
    simp [j_eq,k_eq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma four_squares (M : Block) :
    M.trace^2 + (j.val*M).trace^2 + (k.val*M).trace^2 + ((j.val*k.val)*M).trace^2 =
      4 * M.det := by
  simp only [Matrix.mul_apply,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,det_fin_two]
  simp [j_eq,k_eq]
  ring_nf
  simp [Complex.I_sq]
  ring

end Word

end Step

#print axioms Step.Word.j_eq
#print axioms Step.Word.k_eq
#print axioms Step.Word.twirl
#print axioms Step.Word.four_squares

end YMCS.Torus.WilsonLoop.Time
