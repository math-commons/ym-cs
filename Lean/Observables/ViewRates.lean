import ViewTail

/-!
# Two growth rates and one summable allowance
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

def growth (l : ℕ+) : ℝ := 2*(l.val:ℝ)^4
def responseRate (l : ℕ+) : ℝ := 4*(l.val:ℝ)^3
def mult (n : ℕ) : ℝ := 16+2*exp 8*n
def roomAt (K : ℝ) (h : ℕ) := K*(1+(1/2:ℝ)^h)
def entrySize (K : ℝ) (l : ℕ+) (w : Fin n → ℝ) (h : ℕ) := tagRates K (growth l) w h
def fullSize (K : ℝ) (l : ℕ+) (w : Fin n → ℝ) (h : ℕ) :=
  tagRates (mult n * K) (growth l) w h
def incrementAt (K : ℝ) (h : ℕ) := K/2 * (1/2:ℝ)^h

lemma grow (a : 2 ≤ l.val) : 4 ≤ growth l := by
  have b : (2:ℝ) ≤ l.val := by exact_mod_cast a
  have h := pow_le_pow_left₀ (by norm_num) b 4
  unfold growth
  linarith

lemma base_pos (a : 0 < K) (y : ∀ i, 0 < w i) (l : ℕ+) (j : ℕ) (i : Fin n) :
    0 < entrySize K l w j i :=
  mul_pos (mul_pos a (pow_pos (by unfold growth; positivity) _)) (y i)

lemma multiplier (n : ℕ) : 16 ≤ mult n := le_add_of_nonneg_right (by positivity)

lemma full_eq (K : ℝ) (l : ℕ+) (w : Fin n → ℝ) (j : ℕ) (i : Fin n) :
    fullSize K l w j i = mult n * entrySize K l w j i := by
  unfold fullSize entrySize tagRates
  ring

lemma full_pos (a : 0 < K) (y : ∀ i, 0 < w i) (l : ℕ+) (j : ℕ) (i : Fin n) :
    0 < fullSize K l w j i := by
  rw [full_eq]
  exact mul_pos (by linarith [multiplier n]) (base_pos a y l j i)

lemma grow_step (e : 2 ≤ l.val) (a : 0 < K) (y : ∀ i, 0 < w i) (j : ℕ) (i : Fin n) :
    4 * entrySize K l w j i ≤ entrySize K l w (j+1) i := by
  refine (mul_le_mul_of_nonneg_right (grow e) (base_pos a y l j i).le).trans_eq ?_
  unfold entrySize tagRates
  rw [pow_succ]
  ring

lemma room_le (a : 0 < K) (y : ∀ i, 0 < w i) (l : ℕ+) (j : ℕ) (i : Fin n) :
    tagRates (roomAt K j) (growth l) w j i ≤ 2 * entrySize K l w j i := by
  have h := pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) (n:=j)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (add_le_add_right h 1)
    (base_pos a y l j i).le |>.trans_eq (by norm_num))
  unfold entrySize tagRates roomAt
  ring

lemma consume (K : ℝ) (j : ℕ) :
    roomAt K (j+1) + incrementAt K j = roomAt K j := by
  unfold roomAt incrementAt
  rw [pow_succ]
  ring

lemma normalization (a : 0 < K) (y : ∀ i, 0 < w i) (l : ℕ+) (j : ℕ) :
    exp 8 * (∑ i, tagRates (roomAt K j) (growth l) w j i / fullSize K l w j i) ≤ 1 := by
  have v : 0 < mult n := by linarith [multiplier n]
  have u (i : Fin n) :
      tagRates (roomAt K j) (growth l) w j i / fullSize K l w j i ≤ 2 / mult n := by
    refine (div_le_div_of_nonneg_right (room_le a y l j i) (full_pos a y l j i).le).trans_eq ?_
    rw [full_eq]
    have := base_pos a y l j i
    field_simp
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => u i) (exp_pos _).le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ v]
  unfold mult
  linarith

#print axioms grow
#print axioms base_pos
#print axioms multiplier
#print axioms full_eq
#print axioms full_pos
#print axioms grow_step
#print axioms room_le
#print axioms consume
#print axioms normalization

end YMCS.Marked.XJ.Match.Compatible
