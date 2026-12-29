import OrbitRated

/-!
# A fourth power at one site, with the exact parent as anchor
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

variable {q₅ : Fin n → Site M} {w₁ : Fin n → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

variable {z z₁ : Fin n → ℂ} {T₀ T₁ : ℝ} {ψ₁ : Fin n → Field M → ℂ}

variable {K : ℝ} {V₅ : Set (View n M)} {C₅ : Field M → Field (Cells.fine l M)}

variable {D₂ : Allowance S₀} {t₀ : ℝ} {h₀ : ℕ}

variable {i₀ j₀ : Fin n} {T₅ : Field N → Field M} {m₀ d₀ : ℕ}

variable {V₆ : Set (View n N)} {C₆ : ℝ}

open YMCS.MeanSeries

variable {g₆ : Field M → ℂ} {x₆ : Site M} {x₇ : Site (Cells.fine l M)}

open YMCS.Ward
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {X₇ : AbsoluteComposition.Series (AngleSlot M)} {o₇ : ℂ}

open YMCS.Torus.Prediction
open YMCS.AnalyticHistory (tail axis color)
variable {Y₈ : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))}
    {T₈ : Field M → Field (Cells.fine m M)} {g₈ : Field (Cells.fine m M) → ℂ}
    {x₈ : Site (Cells.fine m M)} {X₈ : AbsoluteComposition.Series (AngleSlot (Cells.fine m M))}


def markCorner (m : ℕ+) (M : Shape) := Ward.Path.corner m ∘
  (locate ∘ AnalyticHistory.tail (M:=M))

structure PotentialBound (p : Setup l τ k) (m : ℕ+) (M : Shape) (C : ℝ)
    (Y : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))) : Prop where
  angle : ∀ a x i, SpatialCost.cost (RowSubstitution.w (markCorner m M) p.s₂.disk.data.pos.le
    {resize (Ward.Path.ratio m) (locate x)}) (Y a x i) ≤ min 1 (C*Ward.Path.ratio m)
  face : ∀ a x i j, SpatialCost.cost (RowSubstitution.w (markCorner m M) p.s₂.disk.data.pos.le
    {resize (Ward.Path.ratio m) (locate x)}) (curl (Y a) x i j) ≤
      C*Ward.Path.ratio m*Ward.Path.ratio m

set_option maxHeartbeats 1200000 in
theorem PotentialBound.at_one (z : PotentialBound p m M C Y₈) (c : 0 ≤ C)
    (a : SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x₈) X₈ ≤ B)
    (zero : Ward.Scalar.value X₈ 0 = 0)
    (fixed : Ward.Link.Gauge X₈ (p.t/2)) :
    SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (parent m M x₈))
      (AbsoluteComposition.subst X₈ (atSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color Y₈)) ≤
      Ward.Path.charge p.s₂.r C * Ward.Path.ratio m ^ 4 * B := by
  let q : AngleSlot M → _ := locate ∘ AnalyticHistory.tail
  let f : Ward.Link.Column (Cells.fine m M) → AbsoluteComposition.Series (AngleSlot M) :=
    fun j => Ward.Path.gauge x₈ j.1 (Y₈ j.2)
  have law : Ward.Laws X₈ (atSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color Y₈) (gradSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color x₈ Y₈) 4 :=
    Ward.Link.full (half_pos p.pos).ne' fixed zero _ f
  have e := Ward.Path.power AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color x₈ Y₈ (markCorner m M) X₈ p.s₂.disk.data.pos
    (ratio_pos m) c z.angle z.face (countSide m) (ratio_one m) law
  have price : 0 ≤ Ward.Path.price p.s₂.r C :=
    (by positivity : (0:ℝ) ≤ 48^4).trans (le_max_right _ _)
  refine (shiftCost m q p.s₂.disk.data.pos.le x₈ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (e.trans
    (mul_le_mul_of_nonneg_left a (by positivity))) (exp_pos _).le).trans_eq ?_
  rw [Ward.Path.charge];ring

#print axioms PotentialBound.at_one

end YMCS.Marked.XJ.Match.Compatible
