import TorusMarkPlane
import TorusMarkPositive
import StripCutWordBandEventL2WilsonDispTwistThermalPositive
/-! Realize the diagonal clover on the chosen time slice as a mask for the exact signed transfer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Bridge Bridge.Plane Bridge.Chart
open YMCS.Five.Exterior.Strip.Cutoff
open YMCS.Five.Exterior.Strip.Cutoff.Words
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
open Thermal Conditional
variable {A B m l : ℕ}

def corner (A B m l : ℕ) : Site (Conditional.box A B m l) :=
  Plane.point (N:=Conditional.box A B m l) (stamp A B m l) (0,level m l)

def normal (A B m l : ℕ) (U : Space A B m l) :=
  component (blades U (corner A B m l) 2) (blades U (corner A B m l) 2)

def normalMask (A B m l : ℕ) : SliceTest A B where
  f X := normal A B m l (Thermal.replace m l X 1)
  meas := ((component_cont (N:=Conditional.box A B m l) (corner A B m l) 2 2).comp
    ((replace_cont A B m l).comp (continuous_id.prodMk continuous_const))).measurable
  pos _ := (component_range _ _ _).1
  hi _ := (component_range _ _ _).2

lemma mask_read (U : Space A B m l) :
    (normalMask A B m l).f (atSlice A B m l U) = normal A B m l U := by
  let x := corner A B m l
  let V := Thermal.replace m l (atSlice A B m l U) (1 : Space A B m l)
  have e : atSlice A B m l V = atSlice A B m l U := replace_read _ _
  have t := equal_plane (U:=V) (V:=U) (s:=level m l) (stamp A B m l) e
  have q : blades V x 2 = blades U x 2 := by
    funext s
    exact normal_leaf t (x:=x) rfl _ _
  change component (blades V x 2) (blades V x 2) = component (blades U x 2) (blades U x 2)
  rw [q]

end YMCS.Marked.Stencil
end
