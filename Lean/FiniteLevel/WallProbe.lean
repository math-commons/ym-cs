import WallRefresh
/-!
# A spatial insertion in the signed Wilson integral is a positive mixture at even times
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

variable {n : ℕ}

lemma Step.circuit_cont [Group X] [Group G] [DecidableEq J] (A : Step X G J) :
    Continuous (A.circuit (n:=n)) := by
  have c : Continuous (openAt (X:=X) (G:=G) (n:=n)) := by
    unfold openAt
    fun_prop
  change Continuous (fun a : Orbit X G n => A.circuit a)
  simp_rw [A.opening]
  exact ((A.smooth ((continuous_apply _).comp c.fst)
    ((continuous_apply _).comp c.fst) ((continuous_apply _).comp continuous_snd)).matrix_mul
    (A.path_cont.comp c)).matrix_trace

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} (e : (N 2).val = n+1) (l : ℕ) (β r : ℝ)

def probe (f : Links N → ℂ) :=
  ∫ U, f (Plane.links e U 0) *
    (density β l U * (SiteCut.admitted r U : ℂ)) ∂prior N

theorem disintegrate {f : Links N → ℂ} (cf : Continuous f) :
    probe e l β r f = ∫ x, f x * fixed e l β r x ∂sides N := by
  obtain ⟨I,t,d,b,H,a,_⟩ := unpaired (filled (Row N)) l
  haveI : (sides N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have q : MeasurePreserving (grouping e) (prior N) (Plane.law N n) := split_law e
  let A := moveLink a β r
  calc
    _ = ∫ v, f (v.1 0) * A.circuit v ∂periodic (sides N) (upright N) n := by
      change _ = ∫ v, f (v.1 0) * A.circuit v ∂Plane.law N n
      rw [probe,← q.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← integrand a β r e]
      rfl
    _ = _ := by
      rw [average_wall cf A.circuit_cont]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [pinned_trace a]
      congr 1
      exact A.pinned x n

theorem fixed_cont :
    Continuous (fixed e l β r) := by
  obtain ⟨I,t,d,b,H,a,_⟩ := unpaired (filled (Row N)) l
  change Continuous (fun x => fixed e l β r x)
  simp_rw [pinned_trace a]
  exact (Kernel.smooth _ continuous_id continuous_id).matrix_trace

#print axioms Step.circuit_cont
#print axioms disintegrate
#print axioms fixed_cont

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
