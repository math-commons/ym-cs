import ParityWilsonHarmonic
/-!
# A cyclic permutation of the three Lie algebra colors

The global SU(2) frame is the unit quaternion (1+i+j+k)/2.
Conjugating the actual links preserves the normalized determinant.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}
open Matrix Prediction

def cycleBlock : Torus.Block :=
  !![(1+Complex.I)/2,(1+Complex.I)/2;(-1+Complex.I)/2,(1-Complex.I)/2]

lemma cycle_det : cycleBlock.det = 1 := by
  simp [cycleBlock,det_fin_two]
  linear_combination (-1/2 : ℂ) * Complex.I_sq

def frame : SU := by
  have h : QuaternionForm cycleBlock := by
    have two : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
    constructor <;> simp [cycleBlock,two] <;> ring
  exact ⟨cycleBlock,mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,quaternion_adjugate h,Matrix.mul_adjugate,cycle_det,one_smul]),
    cycle_det⟩⟩

def permute (v : Axis → ℝ) := fun i => v (i+2)

lemma intertwine (v : Axis → ℝ) :
    cycleBlock * algebra v = algebra (permute v) * cycleBlock := by
  have a : (0:Axis)+2 = 2 := by decide
  have b : (1:Axis)+2 = 0 := by decide
  have c : (2:Axis)+2 = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cycleBlock,algebra,Matrix.mul_apply,Fin.sum_univ_two,permute,a,b,c] <;>
    simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma line_intertwine (v : Axis → ℝ) :
    cycleBlock * Vacuum.line v 1 = Vacuum.line (permute v) 1 * cycleBlock := by
  simp [Vacuum.line,mul_add,add_mul,intertwine]

lemma curve_intertwine (v : Axis → ℝ) :
    frame * curve v 1 * frame⁻¹ = curve (permute v) 1 := by
  have a := congrArg Matrix.det (line_intertwine v)
  rw [Matrix.det_mul,Matrix.det_mul,cycle_det,one_mul,mul_one] at a
  have e : Link.weight v 1 = Link.weight (permute v) 1 := by
    unfold Link.weight Prediction.size
    rw [a]
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change cycleBlock * (curve _ _).val = (curve _ _).val * cycleBlock
  rw [Link.normalized,Link.normalized,e,Matrix.smul_mul,Matrix.mul_smul,line_intertwine]

def cycle : Vars N →L[ℝ] Vars N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u j => u (j.1,j.2+2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem cycle_odd (u : Vars N) : odd (cycle u) = odd u := by
  have e : Vacuum.lift (assemble N (cycle u)) =
      rotate (fun _ => frame) (Vacuum.lift (assemble N u)) := by
    funext j
    exact (curve_intertwine (assemble N u j)).symm
  rw [odd,odd,ratio,ratio,e,determinant_rotated]

theorem cycle_hessian (u v : Vars N) :
    D₂ odd 0 (cycle u) (cycle v) = D₂ odd 0 u v := by
  rw [transform cycle 1 (fun u => by rw [cycle_odd,one_mul]),one_mul]

#print axioms cycle_det
#print axioms cycle_odd
#print axioms cycle_hessian
end YMCS.Curvature.Block.Wilson
end
