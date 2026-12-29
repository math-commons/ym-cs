import PeakMetricSpatial
/-!
# Realize signed coordinate paths by the actual vacant link transports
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
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

def straight (a b : List Axis) :=
  a.map (fun i => (i,false)) ++ b.map (fun i => (i,true))

theorem along_straight (M : Shape) (a b : List Axis) (v : Lattice.Uniform M) :
    along (direct (blank M)) (straight a b) v = slide (Lattice.offset M a - Lattice.offset M b) v := by
  induction a with
  | nil =>
    induction b with
    | nil => funext x; simp [straight,along,Lattice.offset,slide]
    | cons i b ih =>
      change (direct (blank M) i).symm (along _ (straight [] b) v) = _
      rw [ih,blank_back,slide_add]
      simp only [Lattice.offset,zero_sub,neg_add_rev,add_comm]
  | cons i a ih =>
    change direct (blank M) i (along _ (straight a b) v) = _
    rw [ih,blank_at,slide_add,Lattice.offset,add_sub_assoc]

def leg (x : Site M) (i : Axis) :=
  List.replicate (x i).valMinAbs.toNat i
def backLeg (x : Site M) (i : Axis) :=
  List.replicate (-(x i).valMinAbs).toNat i

def front (x : Site M) := leg x 0 ++ leg x 1 ++ leg x 2
def rear (x : Site M) := backLeg x 0 ++ backLeg x 1 ++ backLeg x 2

theorem ends_at (x : Site M) : Lattice.offset M (front x) - Lattice.offset M (rear x) = x := by
  funext i
  have e : ((x i).valMinAbs.toNat:ℤ) - ((-(x i).valMinAbs).toNat:ℤ) = (x i).valMinAbs := by omega
  have z := congrArg (fun a : ℤ => (a : ZMod (M i).val)) e
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.coe_valMinAbs] at z
  fin_cases i <;> simpa [front,rear,leg,backLeg,offset_append,offset_axis] using! z

#print axioms along_straight
#print axioms ends_at

end YMCS.Peak.Lattice
