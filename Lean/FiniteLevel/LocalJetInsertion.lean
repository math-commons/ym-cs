import LocalJetAnalytic
import SchurLayerQuadratic

/-!
# The exact joint series has the physical Schur tangent
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin 2 → Field (Cells.fine l M) → ℂ}
  {ψ : Fin 2 → Field M → ℂ} {w : Fin 2 → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin 2 → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

open YMCS.Torus.Vacuum.Slice (Form Modes)
open YMCS.Torus.Vacuum.Slice.Continuation
open Forest.Repeated
variable {ε : ℝ} {Y₁ : Field (Cells.fine l M)} {D₃ : Field (Cells.fine l M) → ℝ}
    {T₃ : Form (Slice.bare l M τ D₃ Y₀ Y₁)} {U₁ : Comparison.Window l M}

variable {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {u₁ : Slice.AngleSlot M → ℝ}

variable {ι 𝒜 : Type} [Fintype ι] [LinearOrder ι] [Countable 𝒜]
    {V₀ : Vertices.Input ι 𝒜 Colour.Triple ℂ}
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin 2)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin 2 → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin 2} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin 2 → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin 2 → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin 2 → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}


open YMCS.Curvature.Block

theorem shrink_box (X : Modes l M) (p : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝 0, s • X ∈ Gibbs.box (Free l M) δ := by
  have k : Tendsto (fun s : ℝ => s • X) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear X).continuousAt.tendsto
  filter_upwards [k.eventually (Metric.ball_mem_nhds 0 p)] with s hs
  have b : ‖s • X‖ < δ := by simpa [Metric.mem_ball] using hs
  intro i
  simpa [Metric.mem_closedBall] using (norm_le_pi_norm (s • X) i).trans b.le

set_option maxHeartbeats 1400000 in
theorem schur_insertion_limit {C₀ : Schur.Cov (Cells.fine l M)}
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a)
    (motion : Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B₁ E₁ U₁)
    (r : JointRows p E₁ ε φ w D₄ q₄) (he : 0 < ε)
    (old : Solved τ (Cells.fine l M) β C₀ A₁) (ht : 0 < τ)
    (W : CoreForm E₁ p.t 0) (u : AngleSlot M → ℝ) (X : Modes l M)
    (i : Fin 2) {Q : Tangent (Cells.fine l M) → ℂ} (q : TangentReading (φ i) Q) :
    Tendsto (fun s : ℝ => (w i : ℂ) *
      BoundMarks.value p.s₂ ε (s • X) (fun j => ((s • u) j : ℂ)) (D₄ i) / (s : ℂ)^2)
      (𝓝[≠] 0)
      (𝓝 (Q (lowAngle B₁ p.t u + highAngle W ε X) - Q (lowAngle B₁ p.t u))) := by
  obtain ⟨P,_,_,temp,width,_⟩ := src
  apply actual_quadratic h motion old ht p.room.live W u X q
  have ray : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  filter_upwards [ray.eventually (Metric.ball_mem_nhds 0 p.room.live),
    shrink_box X (div_pos p.room.scale he)] with s hs x
  obtain ⟨T,c,m⟩ := r.2 (s • u) (by simpa [Metric.mem_ball] using
    (Metric.mem_ball.mp hs).le)
  refine ⟨T,?_⟩
  rw [m i _ x,center_word P T temp width q₄ m i]
  ring

#print axioms shrink_box
#print axioms schur_insertion_limit

end YMCS.Marked.XJ.Match.Compatible
