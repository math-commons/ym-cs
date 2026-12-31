import LocalJetAnalytic
import JetPairUpdate
import JetPairGevrey
/-!
# The pair contribution to a scalar increment

A step carries the two actual observables, the exact compact law and a
common analytic chart. Its partial sum is taken at zero retained field.
The choice of coefficient representation is independent of the order.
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

open YMCS.Curvature.Jet
structure PairStep (k : ℤ) where
  l : ℕ+
  M : Shape
  β : ℝ
  τ : ℝ
  ε : ℝ
  γ : ℝ
  ξ : ℝ
  p : Setup l τ k
  laws : Laws (Cells.fine l M)
  window : Comparison.Window l M
  A : Field (Cells.fine l M) → ℝ
  P : Field (Cells.fine l M) → ℝ
  B : Branch l M β τ A
  E : Branch l M β τ P
  hε : 0 ≤ heat τ ε
  φ : Fin 2 → Field (Cells.fine l M) → ℂ
  w : Fin 2 → ℝ
  q : Fin 2 → Site (Cells.fine l M)
  hl : 2 ≤ l.val
  cut : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B E laws window hε
  src : ExactSource p.s₂ E p.t p.c ε p.ε laws.a
  same : p.s₂.r = p.s₁.r
  move : Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E window
  pos : 0 < ε
  sq : β*ε^2 = (l.val:ℝ)
  valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i)
  wp : ∀ i, 0 < w i
  chart : ChartFields p q φ w

namespace PairStep
variable {k : ℤ} (s : PairStep k)

def output := s.β / s.l.val
lemma scale : s.output * s.ε^2 = 1 := by
  rw [output,div_mul_eq_mul_div,s.sq,div_self (by exact_mod_cast s.l.ne_zero)]

def separation := (rateOut s.p.s₂ - s.p.s₂.r) *
  dist (scaledSite s.l (s.q 1)) (scaledSite s.l (s.q 0))

def weight := s.w 0 * s.w 1

lemma wp' : 0 < s.weight := mul_pos (s.wp 0) (s.wp 1)

def value := pairAverage s.window.cut (heat s.τ s.ε) s.laws s.φ (expPoint s.p.t 0)

def Below (L : ℕ → ℂ) : Prop :=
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
    ∀ N, L N = (s.weight:ℂ) *
      BoundMarks.pairBelow s.p.s₂ P (TwoFields.corners s.l s.M) D s.q G ⟨ok.tilt,ok.room⟩ N (fun _ => 0)

set_option maxHeartbeats 1500000 in
theorem expansion : ∃ L, s.Below L ∧ ∀ N,
    ‖s.value - L N‖ ≤ s.weight * exp (-s.separation) * (YMCS.Curvature.Jet.coefficient N / s.p.ε * s.ε)^N := by
  obtain ⟨_,lift⟩ := s.move.coordinates s.pos s.p.room.live s.same
  obtain ⟨D,r⟩ := s.chart.joint lift s.cut.window.forms s.pos s.wp (fun i => (s.valid i).2)
  obtain ⟨P,C,G,ok,temp,width,cost,density,tail⟩ :=
    pair_update_tail s.hl s.cut s.src s.pos s.valid r
  refine ⟨_,⟨D,P,C,G,ok,r,temp,width,cost,density,fun _ => rfl⟩,fun N => ?_⟩
  obtain ⟨X,b,e⟩ := tail N
  have u := e 0 (by simpa using s.p.room.live.le) (fun i => by simp)
  simp only [Pi.zero_apply, Complex.ofReal_zero] at u
  rw [PairStep.value,u,← Complex.ofReal_mul,← weight,mul_add,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.wp',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans b)) s.wp'.le

#print axioms expansion
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
