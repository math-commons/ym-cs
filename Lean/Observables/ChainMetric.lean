import ChainGauge

/-!
# Preserve distances exactly under the nested corner embedding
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

variable {q₈ : ℕ}

variable {T₆ : Field N → Field (Cells.fine l M)}

variable {V₇ W₇ U₇ : Field M} {C₇ : Field N → Field M}
    {D₇ : AngleSlot M → AbsoluteComposition.Series (AngleSlot N)}
    {D₈ : AngleSlot (Cells.fine l M) → AbsoluteComposition.Series (AngleSlot M)}


def unitScale (l : ℕ+) (d : ℕ) := Ward.Path.ratio (dilation l d)

def inUnits (l : ℕ+) (d : ℕ) (x : Site M) : Ward.Path.Point M (unitScale l d) :=
  resize _ (locate x)

lemma units_nonneg (l : ℕ+) (d : ℕ) : 0 ≤ unitScale l d := (Ward.Path.ratio_pos _).le

lemma unitScale_step (l : ℕ+) (d : ℕ) :
    unitScale l (d+1) = unitScale l d * Ward.Path.ratio l := by
  change (↑(l.val^(d+1)):ℝ)⁻¹ = (↑(l.val^d):ℝ)⁻¹ * (l.val:ℝ)⁻¹
  rw [pow_succ,Nat.cast_mul,mul_inv_rev,mul_comm]

def cornerShift (l : ℕ+) (d : ℕ) (M : Shape)
    (x : Ward.Path.Point M (unitScale l d)) : Ward.Path.Point (Cells.fine l M) (unitScale l (d+1)) :=
  inUnits l (d+1) (Cells.start l x.get)

theorem corner_isometry (l : ℕ+) (d : ℕ) (M : Shape) : Isometry (cornerShift l d M) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (inUnits l (d+1) (Cells.start l x.get)) (inUnits l (d+1) (Cells.start l y.get)) =
    dist (inUnits l d x.get) (inUnits l d y.get)
  have h := (Ward.Path.isometry l M).dist_eq (locate x.get) (locate y.get)
  rw [Ward.Path.corner,Ward.Path.corner,Ward.Path.scaled (Ward.Path.ratio_pos _).le] at h
  rw [inUnits,inUnits,inUnits,inUnits,Ward.Path.scaled (units_nonneg l (d+1)),
    Ward.Path.scaled (units_nonneg l d),unitScale_step,mul_assoc]
  exact congrArg (fun z => unitScale l d*z) h

def chainPosition (l : ℕ+) (d : ℕ) (b : Site N → Site M) (i : AngleSlot N) :=
  inUnits l d (b (AnalyticHistory.tail i))

variable {b₈ : Site N → Site M}

def ChainBound (p : Setup l τ k) (d : ℕ) (b : Site N → Site M)
    (D : AngleSlot M → AbsoluteComposition.Series (AngleSlot N)) :=
  ∀ i, SpatialCost.cost (RowSubstitution.w (chainPosition l d b) p.s₂.disk.data.pos.le
    {inUnits l d (AnalyticHistory.tail i)}) (D i) ≤ 1

lemma ChainBound.raise (w : ChainBound p j b₈ D₇) (i : AngleSlot M) :
    SpatialCost.cost (RowSubstitution.w (chainPosition l (j+1) (Cells.start l ∘ b₈))
      p.s₂.disk.data.pos.le
      {inUnits l (j+1) (Cells.start l (AnalyticHistory.tail i))}) (D₇ i) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (w i)
  rw [SpatialCost.cost,SpatialCost.cost]
  apply tsum_congr
  intro u
  have e := (corner_isometry l j M).diam_image
    ({inUnits l j (AnalyticHistory.tail i)} ∪ chainPosition l j b₈ '' (u.support : Set (AngleSlot N)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at e
  simp only [RowSubstitution.w]
  rw [← e]
  rfl

#print axioms units_nonneg
#print axioms unitScale_step
#print axioms corner_isometry
#print axioms ChainBound.raise

end YMCS.Marked.XJ.Match.Compatible
