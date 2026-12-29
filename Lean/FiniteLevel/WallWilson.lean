import WallAction
/-!
# The signed clipped Wilson integral equals one continuous kernel trace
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

def moveLink :=
  weighted β r (Plane.model (N:=N) (le_refl (0:ℝ)) 0 h)

def thermal := (moveLink h β r).mean (upright N)

lemma reverse_thermal : (thermal h β r).adj = thermal h β r := by
  haveI : (upright N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright N).IsInvInvariant := ⟨(inverse_law (ν:=upright N)).map_eq⟩
  exact Step.mean_symm _ (weighted_reverse β r _)

variable (e : (N 2).val = n+1)
include e in
lemma integrand (U : Field N) :
    (moveLink h β r).circuit (Plane.slices e U) =
      density β l U * (SiteCut.admitted r U : ℂ) := by
  rw [moveLink,weighted_cycle,Plane.slices]
  dsimp only
  rw [← all_prices e,Plane.charged_identity e]
  simp [Plane.charge,Vacuum.Forest.Coupling.polynomial,Vacuum.Forest.Coupling.plaquette,
    density,Torus.determinant,not_lt.mpr (Int.natCast_nonneg l)]
  ring

include e in
theorem integral_cycle :
    SiteCut.capped N β l (SiteCut.ramp r) =
      ∫ a, (moveLink h β r).circuit a ∂periodic (sides N) (upright N) n := by
  have q : MeasurePreserving (grouping e) (prior N) (Plane.law N n) := split_law e
  change _ = ∫ a, (moveLink h β r).circuit a ∂Plane.law N n
  rw [← q.integral_comp']
  exact integral_congr_ae (Eventually.of_forall fun U => (integrand h β r e U).symm)

include e in
theorem exact_trace :
    SiteCut.capped N β l (SiteCut.ramp r) =
      ((thermal h β r).iterate (sides N) n).loop (sides N) := by
  haveI : (sides N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  rw [integral_cycle h β r e,Step.sewing]
  rfl

#print axioms reverse_thermal
#print axioms integrand
#print axioms integral_cycle
#print axioms exact_trace

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
