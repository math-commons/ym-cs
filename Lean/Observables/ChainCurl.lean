import ChainCost

/-!
# An unconditional uniform bound on the curl rows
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

variable {b₈ : Site N → Site M}


lemma minus_cost {Ι : Type} [AddCommMonoid Ι] (u : SpatialCost.Weight Ι)
    (X Y : AbsoluteSeries.A Ι) :
    SpatialCost.cost u (X-Y) ≤ SpatialCost.cost u X + SpatialCost.cost u Y := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using
    (addCost u X ((-1:ℝ) • Y)).trans (add_le_add_right (scaleCost u Y (-1)).le _)

def curlPrice (p : Setup l τ k) := 2+2*exp p.s₂.r

lemma UnitBound.neighbor (x : UnitBound p m M Y₈) (a : Axis)
    (y : Site (Cells.fine m M)) (i j : Axis) :
    SpatialCost.cost (RowSubstitution.w (markCorner m M) p.s₂.disk.data.pos.le
      {resize (Ward.Path.ratio m) (locate y)}) (Y₈ a (y + Prediction.d _ i) j) ≤ exp p.s₂.r := by
  have t : dist (resize (Ward.Path.ratio m) (locate y))
      (resize (Ward.Path.ratio m) (locate (y+Prediction.d _ i))) ≤ 1 := by
    rw [Ward.Path.scaled (Ward.Path.ratio_pos _).le]
    exact mul_le_one₀ (Ward.Path.ratio_one _) dist_nonneg (WilsonFree.step_len _ _)
  refine (moveCost _ _ _ (resize (Ward.Path.ratio m) (locate (y+Prediction.d _ i))) _).trans ?_
  exact (mul_le_of_le_one_right (exp_pos _).le (x a _ j)).trans
    (exp_le_exp.mpr (mul_le_of_le_one_right p.s₂.disk.data.pos.le t))

theorem UnitBound.curl_price (x : UnitBound p m M Y₈) (a : Axis)
    (y : Site (Cells.fine m M)) (i j : Axis) :
    SpatialCost.cost (RowSubstitution.w (markCorner m M) p.s₂.disk.data.pos.le
      {resize (Ward.Path.ratio m) (locate y)}) (curl (Y₈ a) y i j) ≤ curlPrice p := by
  unfold curl
  refine (minus_cost _ _ _).trans ((add_le_add
    ((minus_cost _ _ _).trans (add_le_add
      ((addCost _ _ _).trans (add_le_add (x a y i) (x.neighbor a y i j)))
      (x.neighbor a y j i))) (x a y j)).trans_eq ?_)
  unfold curlPrice
  ring

#print axioms minus_cost
#print axioms UnitBound.neighbor
#print axioms UnitBound.curl_price

end YMCS.Marked.XJ.Match.Compatible
