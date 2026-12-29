import ChainLong

/-!
# The deterministic difference at bounded depth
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


lemma direct_rated (h : Narrow l p.t) (i : Fin n) :
    Rated p (address (Cells.fine l M) A i) (directCoarse l M A P F i)
      (F^4 * (exp (p.s₂.r * (2*(19*l.val)))*(128*2^8))) := by
  have z : Rated p (address (Cells.fine l M) A i)
      (fieldAt M A P i ∘ Vacuum.predict l M)
      (exp (p.s₂.r * (2*(19*l.val)))*(128*2^8)) :=
    prediction_rated h i (clover_word (address M A i) (P i) (by norm_num))
  exact z.physical (by positivity) F

lemma fixed_difference (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (F : ℝ) (i : Fin n) : GaugeFixed (directDiff l M A P F i) := by
  intro g U
  unfold directDiff fineInput directCoarse fieldAt Shell.LocalPhase.baseY
  rw [Y_rotated,Slice.covariance,Y_rotated]

def directPrice (p : Setup l τ k) := 2*rawPrice p (exp (p.s₂.r*3))

theorem Arc.raw (h : Narrow l p.t) (v : Arc p A₁ (l.val*F) T₆ j) (f : 0 < F)
    (A : Locations n) (P : Fin n → Label) (i : Fin n) :
    Rated p (address N A i) (directDiff l M A P F i ∘ T₆)
      (directPrice p*(l.val*F)^4) := by
  have x := (raw_clover h M A P i).physical (by positivity) (l.val*F)
  have y := direct_rated (F:=F) (M:=M) (A:=A) (P:=P) h i
  have z := v.uniform ((fixed_difference l M A P F i).orbits p) (x.minus y)
  apply z.relax
  let q := exp (p.s₂.r * (2*(19*l.val)))*(128*2^8)
  have b : F^4 ≤ (l.val*F)^4 := pow_le_pow_left₀ f.le
    (le_mul_of_one_le_left f.le (by exact_mod_cast l.pos)) _
  have k := mul_le_mul_of_nonneg_right b (show 0 ≤ q by unfold q; positivity)
  unfold directPrice rawPrice
  unfold q at k
  linarith only [mul_le_mul_of_nonneg_left k (exp_pos (p.s₂.r*3)).le]

lemma short_price (h : j ≤ q) (y : 0 ≤ C) (F : ℝ) (l : ℕ+) :
    C*(l.val*F)^4 ≤ C*growth l^q*(l.val*F/l.val^j)^4*(1/2:ℝ)^j := by
  have g : 1 ≤ growth l := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast l.pos))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g h) y) (by positivity))
    (by positivity))
  rw [growth,mul_pow (2:ℝ),div_pow,div_pow,one_pow,← pow_mul,← pow_mul,mul_comm 4 j]
  field_simp

#print axioms direct_rated
#print axioms fixed_difference
#print axioms Arc.raw
#print axioms short_price

end YMCS.Marked.XJ.Match.Compatible
