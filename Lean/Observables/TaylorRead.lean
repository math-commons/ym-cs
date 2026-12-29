import TaylorIdentity

/-!
# Evaluation in a real background on the physical window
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

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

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
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin n)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin n → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin n → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

lemma to_complex (a : ∀ i, |u₁ i| ≤ 1) :
    ScoreRows.Propagation.Conversion.coord (MeanSeries.unitPoint u₁ a) =
      fun i => (u₁ i:ℂ) := by
  funext i
  rw [ScoreRows.Propagation.Conversion.coord,MeanSeries.unitPoint,Occurrence.point]

set_option maxHeartbeats 1500000 in
theorem read_correction [LinearOrder (Free l M)]
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (t : 0 < ε) (b : ‖u₁‖ ≤ p.c)
    (T : CoreForm E₁ p.t u₁)
    (temp : P₀.t = ε) (width : P₀.δ = p.ε)
    (ok : TwoFields.Coarse.Ready p.s₂ ξ₄ P₀)
    (cost : TwoFields.Anchors p.s₂ (TwoFields.corners l M) ξ₄ G₄)
    (price : exp 8 * (∑ i, SpatialCost.cost
      (BoundMarks.toll p.s₂ (TwoFields.corners l M) (q₄ i)) (D₄ i)) ≤ 1)
    (valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (a : ∀ i, |u₁ i| ≤ 1)
    (org : signedPacket T J₀.a ε (p.ε/ε) 0 ≠ 0)
    (scale : ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε), signedPacket T J₀.a ε (p.ε/ε) X =
      signedPacket T J₀.a ε (p.ε/ε) 0 * Complex.exp
        (∑' i, TwoFields.factors p.s₂ (TwoFields.corners l M) (fun j => (u₁ j:ℂ)) i *
          (TwoFields.input p.s₂ (TwoFields.corners l M) G₄).term P₀ X i))
    (field : ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) = (w i:ℂ) * (BoundMarks.value p.s₂ ε X
        (fun j => (u₁ j:ℂ)) (D₄ i) + c₁ i)) :
    ∀ i, averageMark U₁.cut (heat τ ε) J₀ φ i (expPoint p.t u₁) - (w i:ℂ) * c₁ i =
      (w i:ℂ) * BoundMarks.correction p.s₂ P₀ (TwoFields.corners l M) D₄ q₄ G₄
        ⟨ok.tilt,ok.room⟩ i (fun j => (u₁ j:ℂ)) := by
  let z := TwoFields.corners l M
  let u := fun j => (u₁ j:ℂ)
  have hu : ∀ j, ‖u j‖ ≤ 1 := fun j => by simpa [u] using a j
  have r := TwoFields.joint_row p.s₂ z G₄ cost ok.toTuning
  have m := BoundMarks.small p.s₂ P₀ z D₄ q₄ ok.radius price
  have plain := actual_plain p.s₂ z G₄ u hu
  have v := (RootError.disk (TagStep.from_unit (TwoFields.input p.s₂ z G₄)
    (TwoFields.factors p.s₂ z u) plain.cost ∅) (rate_pos _).le plain.nn).1
  have pay := BoundMarks.placed p.s₂ z D₄ q₄
  have y := (RootError.disk (TagStep.from_unit (BoundMarks.high p.s₂ z D₄ q₄)
    (BoundMarks.repay p.s₂ z q₄) pay.cost ∅) (rate_pos _).le pay.nn).1
  have yy : ∀ i, ‖TaylorLog.decorate BoundMarks.external u
      (BoundMarks.repay p.s₂ z q₄) i‖ ≤ 1 := fun i =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((Occurrence.character u hu).le _) (norm_nonneg _) (y i))
  have same : Torus.rotate 1 (expPoint p.t u₁) = expPoint p.t u₁ := by
    funext e
    simp [Torus.rotate]
  intro i
  unfold BoundMarks.correction
  rw [BoundMarks.separated]
  refine exact_attached (a':=Prod.fst) h t b 1 same T ⟨ok.tilt,ok.room⟩ r m v yy
    temp width valid org scale ?_ i
  intro j X hx
  have x : X ∈ Gibbs.box (Free l M) (P₀.δ/P₀.t) := by rwa [width,temp]
  rw [BoundMarks.series p.s₂ P₀ z D₄ q₄ _ x,temp]
  exact field j X hx

#print axioms to_complex
#print axioms read_correction

end YMCS.Marked.XJ.Match.Compatible
