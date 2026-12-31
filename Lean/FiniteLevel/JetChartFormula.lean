import JetSixth
import JetResolution
/-!
# The principal and first interaction polynomials of the actual chart

The direct and inherited alphabets have two and one auxiliary tag sites
respectively. All their Gaussian averages use the same physical cutoff.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

namespace Resolution
variable (v : Resolution a)

def probes := BoundMarks.alphabet s.p.s₂ (TwoFields.corners s.l s.M) v.D s.q v.G
def mixed := BoundMarks.alphabet s.p.s₂ (TwoFields.corners s.l s.M) v.H a.q v.G
def factors (s : PairStep k) := BoundMarks.originFactors s.p.s₂ (TwoFields.corners s.l s.M) s.q
def jointFactors (a : Inherited s) := BoundMarks.originFactors s.p.s₂ (TwoFields.corners s.l s.M) a.q

def directBase := (s.weight : ℂ) * YMCS.Curvature.Jet.covariance
  (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
  (quadField v.probes v.P BoundMarks.tag (factors s) v.spare 0)
  (quadField v.probes v.P BoundMarks.tag (factors s) v.spare 1)

def carryBase := (a.w 0:ℂ) *
  Response.base v.mixed v.P BoundMarks.tag (jointFactors a) v.spare 0

def directResponse := (s.weight : ℂ) *
  Response.pairResponse v.probes v.P BoundMarks.tag (factors s) v.spare 0 1

def carryResponse := (a.w 0:ℂ) *
  Response.meanResponse v.mixed v.P BoundMarks.tag (jointFactors a) v.spare 0

def gaussianTerm := v.carryBase + v.directBase

def interactionTerm := v.carryResponse + v.directResponse

set_option maxHeartbeats 1200000 in
theorem new_pair : v.direct 4 = v.directBase ∧ v.direct 6 = v.directResponse := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b s.q
  let j : Fin 2 ↪ Free s.l s.M ⊕ Fin 2 := YMCS.Marked.Rows.right
  have support : TagMoment.Support v.probes j BoundMarks.tag := YMCS.Marked.Rows.support _ _ _
  constructor
  · exact congrArg ((s.weight:ℂ) * ·)
      (gaussian_pair v.probes v.P (factors s) v.spare row disk j BoundMarks.tag support v.stationary)
  exact congrArg ((s.weight:ℂ) * ·)
    (Response.direct_six v.probes v.P (factors s) v.spare row disk j BoundMarks.tag support
      v.stationary)

set_option maxHeartbeats 1200000 in
theorem previous_pair : v.passed 2 = v.carryBase ∧ v.passed 4 = v.carryResponse := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.H a.q t.radius v.carry.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b a.q
  let j : Fin 1 ↪ Free s.l s.M ⊕ Fin 1 := YMCS.Marked.Rows.right
  have support : TagMoment.Support v.mixed j BoundMarks.tag := YMCS.Marked.Rows.support _ _ _
  have q := v.quiet v.carry a.wp (fun i => (a.valid i).2)
  constructor
  · exact congrArg ((a.w 0:ℂ) * ·)
      (gaussian_mean v.mixed v.P j BoundMarks.tag (jointFactors a) v.spare row disk support q 0)
  exact congrArg ((a.w 0:ℂ) * ·)
    (Response.inherited_four v.mixed v.P BoundMarks.tag (jointFactors a) v.spare row disk j
      support q 0)

theorem identify : v.principal = v.gaussianTerm ∧ v.correction = v.interactionTerm := by
  rw [principal,correction,v.previous_pair.1,v.previous_pair.2,v.new_pair.1,v.new_pair.2]
  exact ⟨rfl,rfl⟩

#print axioms new_pair
#print axioms previous_pair
#print axioms identify
end Resolution
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
