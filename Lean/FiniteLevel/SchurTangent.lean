import SchurJoined
import ResponseBound
/-!
# Free coordinates span precisely the three-color tree slice
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}

def asSpace (x : Fields M) : Space M := fun e c => x c e.1 e.2

def filled (x : Space2 l M) : Fields (fine l M) :=
  fun c y i => fill x (y,i) c

lemma asSpace_add (x y : Fields M) : asSpace (x+y) = asSpace x + asSpace y := rfl

lemma filled_add (x y : Space2 l M) : filled (x+y) = filled x + filled y := by
  funext c z i
  simp only [filled, fill, Pi.add_apply]
  split
  · simp
  rfl

lemma angle_filled (x : Space2 l M) (i : Axis) :
    angle (filled x) i = Vacuum.components (vel (fill x)) i := by
  funext y j
  rw [Vacuum.components, vel, color_algebra]
  rfl

lemma angle_asSpace (x : Fields M) (i : Axis) :
    angle x i = Vacuum.components (vel (asSpace x)) i := by
  funext y j
  rw [Vacuum.components, vel, color_algebra]
  rfl

theorem filled_tree (x : Space2 l M) : filled x ∈ tree l M := by
  intro i
  rw [angle_filled]
  have h := filled_jet (g:=fun t : ℝ => t • x) (zero_smul _ _) (ray_linear x)
  exact tree_tangent h (Eventually.of_forall fun _ => raw_tree_point _) i

theorem tree_fixed {a : Fields (fine l M)} (ha : a ∈ tree l M) (e : Fixed l M) (i : Axis) :
    asSpace a e.val i = 0 := by
  obtain ⟨U,v,h,b,p⟩ := realize (angle_real a) ha
  have z : v e.val = 0 := by
    ext j k
    have g : (fun t => (U t e.val).val j k) =ᶠ[𝓝 (0:ℝ)] fun _ => (1:SU).val j k := by
      filter_upwards with t
      rw [tree_iff.mp (b t) e]
    exact ((h e.val).2 j k).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq g)
  have c := congrFun (congrFun (congrFun p i) e.val.1) e.val.2
  rw [Vacuum.components, Prod.mk.eta, z] at c
  have zero : color 0 i = 0 := by fin_cases i <;> simp [color]
  rw [zero] at c
  exact Complex.ofReal_eq_zero.mp c.symm

theorem filled_onto {a : Fields (fine l M)} (ha : a ∈ tree l M) :
    filled (restrictFree l M (asSpace a)) = a := by
  funext i y j
  rw [filled,fill]
  split
  next h => exact (tree_fixed ha ⟨(y,j),h⟩ i).symm
  rfl

#print axioms asSpace_add
#print axioms filled_add
#print axioms angle_filled
#print axioms angle_asSpace
#print axioms filled_tree
#print axioms tree_fixed
#print axioms filled_onto

end YMCS.Curvature.Block
