import JetGrade
import JetChartBands
import JetMeanLayer
import JetGauge
/-!
# The common chart underlying all four contributions

A resolution records the joint rows and the signed-density identity.
Its leading and next terms are defined by actual homogeneous sums.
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

structure Resolution (a : Inherited s) where
  D : Fin 2 → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))
  H : Fin 1 → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))
  P : Vertices.Parameters
  C : ℝ
  G : TwoFields.Source s.l s.M (AngleSlot s.M)
  ok : TwoFields.Coarse.Ready s.p.s₂ C P
  pair : JointRows s.p s.E s.ε s.φ s.w D s.q
  carry : JointRows s.p s.E s.ε a.field a.w H a.q
  temp : P.t = s.ε
  width : P.δ = s.p.ε
  anchor : TwoFields.Anchors s.p.s₂ (TwoFields.corners s.l s.M) C G
  density : (∀ u : AngleSlot s.M → ℝ, ‖u‖ ≤ s.p.c → ∀ T : CoreForm s.E s.p.t u,
      signedPacket T s.laws.a s.ε (s.p.ε/s.ε) 0 ≠ 0 ∧
      ∀ X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε), signedPacket T s.laws.a s.ε (s.p.ε/s.ε) X =
        signedPacket T s.laws.a s.ε (s.p.ε/s.ε) 0 * Complex.exp
          (∑' a, TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (u j:ℂ)) a *
            (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) G).term P X a))

namespace Resolution
variable (v : Resolution a)

lemma spare : YMCS.Marked.Rows.Spare v.P := ⟨v.ok.tilt,v.ok.room⟩

def direct (n : ℕ) := (s.weight : ℂ) *
  BoundMarks.pairBand s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare n

def passed (n : ℕ) := (a.w 0 : ℂ) *
  BoundMarks.meanBand s.p.s₂ v.P (TwoFields.corners s.l s.M) v.G v.H a.q v.spare n

def principal := v.passed 2 + v.direct 4

def correction := v.passed 4 + v.direct 6

lemma quiet {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ}
    {w : Fin n → ℝ} {D₀ : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}
    (r : JointRows s.p s.E s.ε φ w D₀ q) (wp : ∀ i, 0 < w i)
    (gauge : ∀ i, GaugeFixed (φ i)) :
    Response.Quiet
    (BoundMarks.alphabet s.p.s₂ (TwoFields.corners s.l s.M) D₀ q v.G)
    BoundMarks.tag (BoundMarks.originFactors s.p.s₂ (TwoFields.corners s.l s.M) q) := by
  rintro (z|⟨i,b⟩) ne h
  · exact False.elim (ne rfl)
  change Degrees.deg (TwoFields.high b.val) = 1 at h
  by_cases t : TwoFields.low b.val = 0
  · right
    have e := s.no_linear r wp gauge i b t h
    change (↑(exp _) : ℂ) * (_ • AbsoluteSeries.entry b.val (D₀ i)) = 0
    rw [e,smul_zero,mul_zero]
  left
  change Occurrence.power (0:AngleSlot s.M → ℂ) (TwoFields.low b.val) * _ = 0
  rw [show Occurrence.power (0:AngleSlot s.M → ℂ) (TwoFields.low b.val) = 0 from
    Torus.WilsonLoop.Marked.Ball.origin_power t,zero_mul]

lemma stationary : YMCS.Curvature.Jet.Stationary
    (BoundMarks.alphabet s.p.s₂ (TwoFields.corners s.l s.M) v.D s.q v.G)
    BoundMarks.tag (BoundMarks.originFactors s.p.s₂ (TwoFields.corners s.l s.M) s.q) :=
  v.quiet v.pair s.wp (fun j => (s.valid j).2)

end Resolution

#print axioms Resolution.stationary
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
