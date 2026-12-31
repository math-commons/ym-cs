import ParityReferenceCancel
import ParityResponseMoments
/-!
# The remaining interacting correction is one explicit Gaussian expectation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
variable (i : Fin (A.h.n+1))

theorem signed_moments : (t.signed q i).Moments (t.standard i) :=
  (signed_growth (s:=t.system i) (t.pairCores q i) (q i)).finite

theorem state_moments (m : (t.edge i).first.Response) :
    (m.fields ((t.edge i).high (t.pairCores q i))).Moments (t.standard i) := by
  let v := t.edge i
  let T := t.pairCores q i
  have eq : v.high T = fun Y =>
      YMCS.Curvature.Block.Route.highMap (v.form T) (WithLp.toLp 2 Y) := by
    funext Y
    have e := (v.accepts T).choose_spec.2 0 (WithLp.toLp 2 Y)
    rw [map_zero,map_zero,zero_add,zero_add] at e
    exact e
  change (m.fields (v.high T)).Moments _
  rw [eq]
  exact YMCS.Conditioned.fields_finite _ _

theorem comparable_moments : (A.comparable t ht q i).Moments (t.standard i) := by
  exact A.state_moments t q i ((A.gaussState t ht q i).normalized (A.markScale t))

def integrand := (t.signed q i).difference (A.comparable t ht q i) (t.standard i)

theorem remaining :
    Integrable (A.integrand t ht q i) (t.standard i) ∧
    A.releasedDifference t ht q i =
      (∫ Y, A.integrand t ht q i Y ∂t.standard i) /
        distance L (fraction (separationIndex v l u)) := by
  letI : IsProbabilityMeasure (t.standard i) := YMCS.Conditioned.full_prob
  obtain ⟨a,b⟩ := A.same_marks t ht q i
  have u := (A.signed_moments t q i).difference (A.comparable_moments t ht q i) a b
  refine ⟨u.1,?_⟩
  rw [A.same_law t ht q i,integrand,u.2]

#print axioms signed_moments
#print axioms comparable_moments
#print axioms remaining
end Aligned
end YMCS.Torus.ParityClover.Grid
end
