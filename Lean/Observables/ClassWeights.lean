import ClassPrice

/-!
# Paying for a distinguished scale difference at the endpoint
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


def firstPrice (C H : ℝ) (s : ℕ) := C*H^4*2^s

lemma half_at (m j t d : ℕ) (h : j ≤ m+t+d) :
    (1/2:ℝ)^d ≤ 2^m * 2^t * (1/2:ℝ)^j := by
  have a : (1/2:ℝ)^(m+t+d) ≤ (1/2:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (by positivity))
  rw [pow_add,← pow_add,← mul_assoc,← mul_pow]
  norm_num

lemma weight_at (i r : Fin n) (h : j ≤ m₀+h₀+d₀) :
    (if r = i then (1/2:ℝ)^d₀ else 1) ≤
      2^m₀ * 2^h₀ * weights 1 ((1/2)^j) i r := by
  unfold weights
  split
  · rw [one_mul]
    exact half_at _ _ _ _ h
  rw [mul_one,mul_one,← pow_add]
  exact one_le_pow₀ (by norm_num)

lemma level_price (a : 0 < β) (y : 0 ≤ C)
    (b : β ≤ V*l.val^q) (h : j ≤ m₀+q) (e : h₀ ≤ q) (i r : Fin n) :
    C * (β/l.val^(q-h₀))^4 * (if r = i then (1/2:ℝ)^(q-h₀) else 1) ≤
      entrySize (firstPrice C V m₀) l (weights 1 ((1/2)^j) i) h₀ r := by
  have u : β/l.val^(q-h₀) ≤ V*l.val^h₀ := by
    rw [div_le_iff₀ (by positivity),mul_assoc,← pow_add,Nat.add_sub_of_le e]
    exact b
  have s := weight_at (m₀:=m₀) (h₀:=h₀) (d₀:=q-h₀) (j:=j) i r (by omega)
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 4) y)
    s (by split <;> positivity) (by positivity)).trans_eq ?_
  unfold entrySize firstPrice tagRates growth
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm h₀ 4]
  ring

lemma level_zero (a : 0 < β) (y : 8 ≤ C)
    (b : β ≤ V*l.val^q) (h : j ≤ m₀+q) (i r : Fin n) :
    8 * β^4 ≤ entrySize (firstPrice C V m₀) l (weights 1 ((1/2)^j) i) q r := by
  have p := level_price a (by linarith : 0 ≤ C) b h le_rfl i r
  simpa using (le_trans (mul_le_mul_of_nonneg_right y
    (show 0 ≤ β^4 by positivity)) (by simpa using p :
      C*β^4 ≤ entrySize (firstPrice C V m₀) l (weights 1 ((1/2)^j) i) q r))

#print axioms half_at
#print axioms weight_at
#print axioms level_price
#print axioms level_zero

end YMCS.Marked.XJ.Match.Compatible
