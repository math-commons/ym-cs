import PeakClearPeak
import ForwardOutput
/-!
# Eligibility of the left one-link probe at a peak
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

def singleLink (U : Field M) (x : Site M) (i : Axis) (a : ℝ) (u : Colour.Triple) :
    Field M := fun e => if e = (x,i) then arc u a * U e else U e

theorem singleLink_close (U : Field M) (x : Site M) (i : Axis) (hu : ‖u‖ ≤ 1)
    (ha : |a| ≤ 1) (e : Site M × Axis) :
    op.d (singleLink U x i a u e) (U e) ≤ 2*|a| := by
  rw [singleLink]
  split
  · have eq : op.d (arc u a * U e) (U e) = op.d (arc u a) 1 := by
      simpa using op.right (U e) (arc u a) 1
    rw [eq]
    exact inc_le hu le_rfl ha
  rw [op.zero]
  positivity

theorem singleLink_edit (cap : Cap U h) (link : LinkCap U h b)
    (hh : 0 < h) (sm : h ≤ 1/2) (hx : radius h o x ≤ L)
    (hu : ‖u‖ ≤ 1) (i : Axis) :
    Edit o h L (b+2) 5 U (singleLink U x i (h^4) u) := by
  have hs : h ≤ 1 := by linarith
  have d := singleLink_close U x i hu (a:=h^4) (by
    rw [abs_of_pos (by positivity : 0 < h^4)]
    exact pow_le_one₀ hh.le hs)
  rw [abs_of_pos (by positivity : 0 < h^4)] at d
  refine ⟨?_,?_,?_⟩
  · intro y j hy
    exact if_neg (fun e => hy.not_ge (show radius h o y ≤ L by cases e; exact hx))
  · intro y j
    refine (op.triangle _ (U (y,j)) _).trans ?_
    linarith only [d (y,j),link y j,show h^4 ≤ h from pow_le_of_le_one hh.le hs (by decide)]
  intro y j k
  have z := Forest.face_change d y j k
  linarith only [z,cap y j k,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.le sm 2) (sq_nonneg h),sq_nonneg h]

#print axioms singleLink_close
#print axioms singleLink_edit

end YMCS.Peak.Lattice
