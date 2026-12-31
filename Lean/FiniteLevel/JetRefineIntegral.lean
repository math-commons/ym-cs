import JetRefineDraw
/-!
# Gaussian integrability of the weighted quadratics in the linked chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

def law (j : ℕ) : Measure (Draw s j) := gaussian (Free s.l s.M ⊕ Fin j) v.P

lemma prob (j : ℕ) : IsProbabilityMeasure (v.law j) := gaussian_prob _ _

set_option maxHeartbeats 1200000 in
lemma mark_integrable (i : Fin 2) : Integrable (v.markQuad i) (v.law 2) := by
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
  exact (Response.quad_int v.probes v.P BoundMarks.tag (factors s) v.spare
    row disk v.stationary i).const_mul _

set_option maxHeartbeats 1200000 in
lemma bond_integrable : Integrable v.bondQuad (v.law 1) := by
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
  have q := v.quiet v.carry a.wp (fun i => (a.valid i).2)
  exact (Response.quad_int v.mixed v.P BoundMarks.tag (jointFactors a) v.spare
    row disk q 0).const_mul _

lemma carry_eq : v.carryBase = ∫ X, v.bondQuad X ∂v.law 1 := by
  simp only [carryBase,Response.base,bondQuad,law,integral_const_mul]

lemma direct_eq :
    v.directBase = YMCS.Curvature.Jet.covariance (v.law 2) (v.markQuad 0) (v.markQuad 1) := by
  unfold directBase YMCS.Curvature.Jet.covariance markQuad law PairStep.weight
  simp only [Complex.ofReal_mul,mul_mul_mul_comm (↑(s.w 0) : ℂ) _ (↑(s.w 1) : ℂ),
    integral_const_mul]
  ring

#print axioms mark_integrable
#print axioms bond_integrable
#print axioms carry_eq
#print axioms direct_eq
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
