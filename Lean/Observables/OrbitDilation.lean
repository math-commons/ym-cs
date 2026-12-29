import OrbitEval

/-!
# A single power of the dilation product over the full interval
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


def dilation (l : ℕ+) (d : ℕ) : ℕ+ := ⟨l.val^d,by positivity⟩

lemma Arc.shape (h : Arc p Y F T₅ j) :
    M = Cells.fine (dilation l j) N := by
  induction h with
  | stop =>
    funext i
    apply Subtype.ext
    simp [Cells.fine,dilation]
  | @cons M N β A P B E C T d _ _ ih =>
    rw [ih]
    funext i
    apply Subtype.ext
    change l.val * (l.val^d * (N i).val) = l.val^(d+1) * (N i).val
    rw [pow_succ',mul_assoc]

lemma Arc.gate (h : Arc p Y F T₅ j) (d : 0 < j) : Continuation.Gate p.t := by
  cases h with
  | stop => omega
  | cons e _ =>
    obtain ⟨_,_,_,_,_,_,w⟩ := e.move
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := w.data
    exact g

def LinkBounds (p : Setup l τ k) (C a : ℝ) :=
  ∀ (d : ℕ), 0 < d → ∀ {M : Shape} {Y : Field (Cells.fine (dilation l d) M) → ℝ}
    {β : ℝ} {T : Field M → Field (Cells.fine (dilation l d) M)},
    Arc p Y β T d → a*l.val^d ≤ β → ∃ X,
      PotentialBound p (dilation l d) M C X ∧ ReadsArc p T X

def Fourth (p : Setup l τ k) (B a : ℝ) :=
  ∀ {M N : Shape} {Y : Field M → ℝ} {β : ℝ} {T : Field N → Field M} {d : ℕ},
    Arc p Y β T d → a*(l.val:ℝ)^d ≤ β →
    ∀ {n : ℕ} (A : Locations n) (i : Fin n) (f : Field M → ℂ) (r : ℝ), 0 ≤ r →
      OnOrbits p f → Rated p (address M A i) f r →
      Rated p (address N A i) (f ∘ T) (B*r/(l.val^d:ℝ)^4)

lemma Arc.idle (h : Arc p Y F T₅ 0)
    (w : Rated p (address M A i₀) g B) :
    Rated p (address N A i₀) (g ∘ T₅) B := by
  cases h
  exact w

theorem LinkBounds.fourth (t : LinkBounds p C a) (e : 0 ≤ C) :
    Fourth p (max 1 (Ward.Path.charge p.s₂.r C)) a := by
  intro M N Y β T d path floor n A i f r b h y
  rcases Nat.eq_zero_or_pos d with z|z
  · subst d
    rw [pow_zero,one_pow,div_one]
    exact (path.idle y).relax (le_mul_of_one_le_left b (le_max_left _ _))
  have shape := path.shape
  subst M
  obtain ⟨X,w,u⟩ := t d z path floor
  have v := w.fourth e (path.gate z) u path.small h y
  rw [address_parent] at v
  apply v.relax
  rw [Ward.Path.ratio,show (dilation l d).val = l.val^d from rfl]
  simp only [Nat.cast_pow,inv_pow]
  rw [mul_right_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) b) (by positivity)

#print axioms Arc.shape
#print axioms Arc.gate
#print axioms Arc.idle
#print axioms LinkBounds.fourth

end YMCS.Marked.XJ.Match.Compatible
