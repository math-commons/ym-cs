import ViewRates

/-!
# Inverse coupling pays for one missing power of scale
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

def startingFloor (p : Setup l τ k) (n : ℕ) (D : ℝ) :=
  2 * D * mult n * growth l * correctionPrice p

lemma correction_pos (p : Setup l τ k) : 0 < correctionPrice p := by
  have h := p.room.scale
  unfold correctionPrice
  positivity

lemma floor_pos (p : Setup l τ k) (n : ℕ) (h : 0 < B) : 0 < startingFloor p n B := by
  have a := correction_pos p
  have e : 0 < mult n := by linarith [multiplier n]
  unfold startingFloor growth
  positivity

lemma product_rates (l : ℕ+) (j : ℕ) :
    (1/2:ℝ)^j * responseRate l ^ j * (l.val:ℝ)^j = growth l ^ j := by
  rw [← mul_pow,← mul_pow]
  unfold growth responseRate
  congr 1
  ring

def share (K D : ℝ) (j : ℕ) := incrementAt K j / D

lemma share_nonneg (a : 0 < K) (e : 1 ≤ B) (j : ℕ) : 0 ≤ share K B j := by
  have h := zero_lt_one.trans_le e
  unfold share incrementAt
  positivity

lemma pay_identity (e : 1 ≤ B) (p : Setup l τ k) (K : ℝ) (w : Fin n → ℝ) (j : ℕ) (i : Fin n) :
    fullSize K l w (j+1) i * correctionPrice p =
      tagRates (share K B j) (responseRate l) w j i *
        (startingFloor p n B * (l.val:ℝ)^j) := by
  have f : 0 < B := zero_lt_one.trans_le e
  unfold fullSize tagRates startingFloor share incrementAt
  rw [pow_succ,← product_rates l j]
  field_simp

lemma step_saving (e : 1 ≤ B) (a : 0 < K) (y : ∀ i, 0 < w i)
    (z : startingFloor p n B * (l.val:ℝ)^j ≤ F) (i : Fin n) :
    fullSize K l w (j+1) i * (correctionPrice p / F) ≤
      tagRates (share K B j) (responseRate l) w j i := by
  have c := zero_lt_one.trans_le e
  have f := lt_of_lt_of_le (mul_pos (floor_pos p n c) (by positivity)) z
  rw [← mul_div_assoc,div_le_iff₀ f,pay_identity e]
  exact mul_le_mul_of_nonneg_left z
    (mul_nonneg (mul_nonneg (share_nonneg a e _) (pow_nonneg (by unfold responseRate; positivity) _))
      (y i).le)

lemma share_le (e : 1 ≤ B) (a : 0 < K) (y : ∀ i, 0 < w i)
    (l : ℕ+) (j : ℕ) (i : Fin n) :
    tagRates (share K B j) (responseRate l) w j i ≤ entrySize K l w j i := by
  have b : 0 < B := zero_lt_one.trans_le e
  have h : (1:ℝ) ≤ (l.val:ℝ)^j := one_le_pow₀ (by exact_mod_cast l.pos)
  unfold entrySize tagRates share incrementAt
  rw [← product_rates l j]
  apply mul_le_mul_of_nonneg_right _ (y i).le
  have d : 1 ≤ 2*B*(l.val:ℝ)^j := one_le_mul_of_one_le_of_one_le (by linarith) h
  have v : 0 ≤ responseRate l := by unfold responseRate; positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_right d (pow_nonneg v j)]

#print axioms correction_pos
#print axioms floor_pos
#print axioms product_rates
#print axioms share_nonneg
#print axioms pay_identity
#print axioms step_saving
#print axioms share_le

end YMCS.Marked.XJ.Match.Compatible
