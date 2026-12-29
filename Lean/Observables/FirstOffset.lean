import FirstSheet

/-!
# Taking the first difference before and after projection onto rectangular tori
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}


def shiftFace (u : Axis) (z : Face M) : Face M :=
  (((feet z + Prediction.d _ u,z.1.1.2),z.1.2),z.2)

def rising (u : Axis) (z : Face M) := incidence (shiftFace u z) - incidence z

lemma shift_plane (h : Fits M n) (u k : Axis) (X : Big n) (i j : YM.Axis)
    (v : AngleSlot M) :
    ∑ z, choosePlane (proj h X) k i j z * incidence (shiftFace u z) v =
      ∑ z, choosePlane (proj h (X+YM.Lattice.step u.succ)) k i j z * incidence z v := by
  rw [map_add,spatial]
  cases i using Fin.cases with
  | zero => simp [choosePlane]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [choosePlane]
    | succ j => simp [choosePlane,ite_mul,shiftFace,feet,AnalyticHistory.tail]

lemma motion_on (n : ℕ+) (u : Axis) (V : Body 2 n → ℝ) (x : Body 2 n) :
    (motion (TypeFace 2) n [u.succ] *ᵥ V) x =
      V (x.1+YM.Lattice.step u.succ,x.2) - V x := by
  rw [motion_walk,motion_zero,mul_one,knock_entry]

lemma first_basis (h : Fits M n) (u k : Axis) (y : Body 2 n) (v : AngleSlot M) :
    ∑ z, embedFace h k y z * rising u z v =
      (motion (TypeFace 2) n [u.succ] *ᵥ (d 1 n *ᵥ up h (basis3 k v))) y := by
  rw [motion_on,← testBasis,← testBasis]
  simp only [rising,Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact congrArg (· - _) (shift_plane h u k y.1 _ _ v)

lemma first_down (h : Fits M n) (V : Body 2 n → ℝ)
    (x : Site M) (u : Axis) (b : TypeFace 2) :
    reduce h (fun X => V (X,b)) (x + Prediction.d _ u) - reduce h (fun X => V (X,b)) x =
      reduce h (fun X => (motion (TypeFace 2) n [u.succ] *ᵥ V) (X,b)) x := by
  have y := translated h (fun X => V (X,b)) x (YM.Lattice.step u.succ)
  rw [spatial] at y
  rw [← y]
  simp only [motion_on,reduce,avg_sub]

#print axioms shift_plane
#print axioms motion_on
#print axioms first_basis
#print axioms first_down

end YMCS.Descent.First
