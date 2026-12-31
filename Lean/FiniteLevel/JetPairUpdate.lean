import JetPairJoint
import LocalJetPairUpdate

/-!
# Fixed-order expansion of the compact conditional covariance

One and the same choice of source realizes all orders and every background
in the chart. Its signed density identity is recorded in the conclusion.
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
variable {l : ℕ+} {M : Shape} {β τ ε γ ξ : ℝ} {k : ℤ} {p : Setup l τ k}
    {J₀ : Laws (Cells.fine l M)} {U₁ : Comparison.Window l M}
    {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {φ : Fin 2 → Field (Cells.fine l M) → ℂ} {w : Fin 2 → ℝ}
    {D₄ : Fin 2 → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
    {q₄ : Fin 2 → Site (Cells.fine l M)}

set_option maxHeartbeats 1500000 in
theorem pair_update_tail (hl : 2 ≤ l.val)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a) (t : 0 < ε)
    (valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (r : JointRows p E₁ ε φ w D₄ q₄) :
    ∃ (P : Vertices.Parameters) (C : ℝ) (G : TwoFields.Source l M (AngleSlot M))
      (ok : TwoFields.Coarse.Ready p.s₂ C P),
      P.t = ε ∧ P.δ = p.ε ∧ TwoFields.Anchors p.s₂ (TwoFields.corners l M) C G ∧
      (∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ T : CoreForm E₁ p.t u,
        signedPacket T J₀.a ε (p.ε/ε) 0 ≠ 0 ∧
        ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε), signedPacket T J₀.a ε (p.ε/ε) X =
          signedPacket T J₀.a ε (p.ε/ε) 0 * Complex.exp
            (∑' a, TwoFields.factors p.s₂ (TwoFields.corners l M) (fun j => (u j:ℂ)) a *
              (TwoFields.input p.s₂ (TwoFields.corners l M) G).term P X a)) ∧
      ∀ N : ℕ, ∃ X : AbsoluteComposition.Series (AngleSlot M),
      SpatialCost.cost (BoundMarks.sitePrice (TwoFields.corners l M) p.s₂.r (q₄ 0)
        p.s₂.disk.data.pos.le) X ≤ exp (-((rateOut p.s₂ - p.s₂.r) *
          dist (scaledSite l (q₄ 1)) (scaledSite l (q₄ 0)))) *
          (YMCS.Curvature.Jet.coefficient N / p.ε * ε)^N ∧
      ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ a : ∀ j, |u j| ≤ 1,
      pairAverage U₁.cut (heat τ ε) J₀ φ (expPoint p.t u) =
          (w 0:ℂ) * (w 1:ℂ) *
          (BoundMarks.pairBelow p.s₂ P (TwoFields.corners l M) D₄ q₄ G
            ⟨ok.tilt,ok.room⟩ N (fun j => (u j:ℂ)) + evaluate (MeanSeries.unitPoint u a) X) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨P,C,G,temp,width,ok,cost,sel⟩ := src
  have r₀ : 0 ≤ rateOut p.s₂ - p.s₂.r := by
    have e : (2:ℝ) ≤ l.val := by exact_mod_cast hl
    rw [rateOut]
    nlinarith [p.s₂.disk.data.pos]
  refine ⟨P,C,G,ok,temp,width,cost,?_,?_⟩
  · intro u hu T
    obtain ⟨a,ha⟩ := sel u hu
    have e := ha T
    rw [temp,width,to_complex] at e
    exact e
  intro N
  obtain ⟨X,b,y⟩ := BoundMarks.joint_tail p.s₂ P (TwoFields.corners l M) D₄ q₄ G N
    ⟨ok.tilt,ok.room⟩ cost ok.toTuning r.1 p.s₂.disk.data.pos.le r₀ (by ring)
  refine ⟨X,?_,?_⟩
  · rwa [temp,width] at b
  intro u hu a
  obtain ⟨T,c,field⟩ := r.2 u hu
  obtain ⟨d,z⟩ := sel u hu
  obtain ⟨org,scale⟩ := z T
  rw [temp,width] at org scale
  rw [to_complex] at scale
  rw [read_pair h t hu T temp width ok cost r.1 valid a org scale field]
  exact congrArg ((w 0:ℂ) * (w 1:ℂ) * ·)
    (y (fun j => (u j:ℂ)) (fun j => by simpa using a j))

#print axioms pair_update_tail
end YMCS.Marked.XJ.Match.Compatible
end
