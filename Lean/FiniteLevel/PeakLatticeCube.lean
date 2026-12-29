import PeakLatticeProduct
/-!
# The covariant group cube and its cyclic sine estimate
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
def farSide (U : Field M) (x : Site M) (i j k : Axis) :=
  U (x,i) * Torus.face U (Torus.step x i) j k * (U (x,i))⁻¹

theorem cube (U : Field M) (x : Site M) (i j k : Axis) :
    Torus.face U x i j * farSide U x j i k * Torus.face U x j k =
      farSide U x i j k * Torus.face U x i k * farSide U x k i j := by
  unfold farSide Torus.face
  rw [Torus.steps x j i,Torus.steps x k j,Torus.steps x k i]
  group

lemma Cap.far (f : Cap U h) (x : Site M) (i j k : Axis) :
    op.d (farSide U x i j k) 1 ≤ h^2 := by
  have e := op.left (U (x,i)) (Torus.face U (Torus.step x i) j k) 1
  rw [mul_one] at e
  rw [farSide,← op.right (U (x,i)),mul_assoc,inv_mul_cancel,mul_one,one_mul,e]
  exact f _ _ _

def flux (U : Field M) (x : Site M) (i j k : Axis) :=
  Colour.adjoint (U (x,i)) (sine (Torus.face U (Torus.step x i) j k)) - sine (Torus.face U x j k)

lemma flux_flip (U : Field M) (x : Site M) (i j k : Axis) :
    flux U x i k j = -flux U x i j k := by
  have flip (x : Site M) : Torus.face U x k j = (Torus.face U x j k)⁻¹ := by
    unfold Torus.face
    group
  rw [flux,flux,flip,flip x,sine_inv,sine_inv,map_neg]
  abel

theorem Cap.cube_bound (f : Cap U h) (x : Site M) (i j k : Axis) :
    ‖flux U x i j k + flux U x j k i + flux U x k i j‖ ≤ 6*h^4 := by
  have p₀ := sine_three (f x i j) (f.far x j i k) (f x j k)
  have q₀ := sine_three (f.far x i j k) (f x i k) (f.far x k i j)
  rw [cube] at p₀
  have bound₀ := (norm_sub_le _ _).trans (add_le_add p₀ q₀)
  rw [flux_flip U x j i k]
  unfold flux
  simp only [farSide,sine_turn] at bound₀
  refine le_trans (le_trans ?_ bound₀) (by linarith)
  exact le_of_eq (congrArg (fun v : Colour.Triple => ‖v‖) (by abel))

#print axioms cube
#print axioms flux_flip
#print axioms Cap.cube_bound

end YMCS.Peak.Lattice
