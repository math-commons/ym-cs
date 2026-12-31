import JetPairLayer
import JetMeanJoint
/-!
# The inherited term and the new covariance in a single step

Both low-order sums are obtained with the very same unmarked source.
The inherited increment is measured from the stationary value.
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

namespace PairStep
variable {k : ℤ}

structure Inherited (s : PairStep k) where
  field : Fin 1 → Field (Cells.fine s.l s.M) → ℂ
  w : Fin 1 → ℝ
  q : Fin 1 → Site (Cells.fine s.l s.M)
  valid : ∀ i, Bounded (field i) ∧ GaugeFixed (field i)
  wp : ∀ i, 0 < w i
  chart : ChartFields s.p q field w

namespace Inherited
variable {s : PairStep k} (a : Inherited s)

def mean := averageMark s.window.cut (heat s.τ s.ε) s.laws a.field 0 (expPoint s.p.t 0)

def rest := a.field 0 (s.E.center (expPoint s.p.t 0))

def change := a.mean - a.rest

def Common (L R : ℕ → ℂ) : Prop :=
  ∃ (D : Fin 2 → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M)))
    (P : Vertices.Parameters) (C : ℝ) (G : TwoFields.Source s.l s.M (AngleSlot s.M))
    (ok : TwoFields.Coarse.Ready s.p.s₂ C P),
    JointRows s.p s.E s.ε s.φ s.w D s.q ∧
    P.t = s.ε ∧ P.δ = s.p.ε ∧ TwoFields.Anchors s.p.s₂ (TwoFields.corners s.l s.M) C G ∧
    (∀ u : AngleSlot s.M → ℝ, ‖u‖ ≤ s.p.c → ∀ T : CoreForm s.E s.p.t u,
      signedPacket T s.laws.a s.ε (s.p.ε/s.ε) 0 ≠ 0 ∧
      ∀ X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε), signedPacket T s.laws.a s.ε (s.p.ε/s.ε) X =
        signedPacket T s.laws.a s.ε (s.p.ε/s.ε) 0 * Complex.exp
          (∑' a, TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (u j:ℂ)) a *
            (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) G).term P X a)) ∧
    (∀ N, L N = (s.weight:ℂ) *
      BoundMarks.pairBelow s.p.s₂ P (TwoFields.corners s.l s.M) D s.q G ⟨ok.tilt,ok.room⟩ N (fun _ => 0)) ∧
    ∃ H, JointRows s.p s.E s.ε a.field a.w H a.q ∧
    ∀ N, R N = (a.w 0:ℂ) *
      BoundMarks.meanBelow s.p.s₂ P (TwoFields.corners s.l s.M) H a.q G ⟨ok.tilt,ok.room⟩ 0 N
        (fun _ => 0)

set_option maxHeartbeats 1600000 in
theorem expansion {L} (h : s.Below L) :
    ∃ R, a.Common L R ∧ ∀ N, ‖a.change - R N‖ ≤
      a.w 0 * (YMCS.Curvature.Jet.coefficient N / s.p.ε * s.ε)^N := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨D,P,C,G,ok,r,temp,width,cost,density,low⟩ := h
  obtain ⟨_,lift⟩ := s.move.coordinates s.pos s.p.room.live s.same
  obtain ⟨H,g⟩ := a.chart.joint lift s.cut.window.forms s.pos a.wp (fun i => (a.valid i).2)
  refine ⟨_,⟨D,P,C,G,ok,r,temp,width,cost,density,low,H,g,fun _ => rfl⟩,fun N => ?_⟩
  have b : ‖(0 : AngleSlot s.M → ℝ)‖ ≤ s.p.c := by simpa using s.p.room.live.le
  have z : ∀ i, |(0 : AngleSlot s.M → ℝ) i| ≤ 1 := by simp
  obtain ⟨T,c,field⟩ := g.2 0 b
  obtain ⟨org,scale⟩ := density 0 b T
  obtain ⟨X,price,y⟩ := BoundMarks.mean_below s.p.s₂ P (TwoFields.corners s.l s.M)
    H a.q G N ⟨ok.tilt,ok.room⟩ cost ok.toTuning g.1 0
  have e := read_correction s.cut s.pos b T temp width ok cost g.1 a.valid z org scale field 0
  have u := y (fun j => ((0 : AngleSlot s.M → ℝ) j : ℂ)) (fun j => by simp)
  rw [u] at e
  simp only [Pi.zero_apply,Complex.ofReal_zero] at e
  rw [change,mean,rest,center_word P T temp width a.q field 0,e,mul_add,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a.wp 0)]
  rw [temp,width] at price
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans price)) (a.wp 0).le

#print axioms expansion
end Inherited
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
