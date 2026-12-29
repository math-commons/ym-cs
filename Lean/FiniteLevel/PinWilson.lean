import PinCircuit
/-!
# A pointwise identity for the pinned Wilson integral including null boundaries
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling
variable [DecidableEq J] {l : ℕ} {F : AllMat (Row N) → Mat J}
  (h : Amplifies (fun z => z^l) F) (β r : ℝ)

variable (e : (N 2).val = n+1)

def hold (e : (N 2).val = n+1) (x : Links N) (U : Field N) :=
  Plane.assemble e (onOrbit x (Plane.slices e U))

lemma hold_rows (x : Links N) (U : Field N) (t : Fin (n+1)) :
    Plane.links e (hold e x U) t = if t = 0 then x else Plane.links e U t := by
  have a := congrArg Prod.fst (Plane.restore e (onOrbit x (Plane.slices e U)))
  exact congrFun a t

lemma hold_line (x : Links N) (U : Field N) :
    Plane.line e (hold e x U) = Plane.line e U :=
  congrArg Prod.snd (Plane.restore e (onOrbit x (Plane.slices e U)))

def fixed (e : (N 2).val = n+1) (l : ℕ) (β r : ℝ) (x : Links N) :=
  ∫ U, density β l (hold e x U) * (SiteCut.admitted r (hold e x U) : ℂ) ∂prior N

include h in
theorem pinned_trace (x : Links N) :
    fixed e l β r x = trace (((thermal h β r).iterate (sides N) n).run x x) := by
  haveI : (sides N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have q : MeasurePreserving (grouping e) (prior N) (Plane.law N n) := split_law e
  rw [thermal,← Step.pinned]
  change _ = ∫ a, (moveLink h β r).circuit (onOrbit x a) ∂Plane.law N n
  rw [fixed,← q.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have u := integrand h β r e (hold e x U)
  rw [hold,Plane.restore] at u
  exact u.symm

theorem pinned_diagonal {d : ℕ} (p : (N 2).val = twice d + 1) (x : Links N) :
    fixed p l β r x = (((thermal h β r).iterate (sides N) d).diagonal (sides N) x : ℂ) := by
  rw [pinned_trace h,twice,Kernel.split,← Kernel.diag_trace,
    Kernel.iterate_symm _ (reverse_thermal h β r)]

#print axioms hold_rows
#print axioms hold_line
#print axioms pinned_trace
#print axioms pinned_diagonal

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
