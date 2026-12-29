import ClassStart

/-!
# The stationary estimates apply on the selected suffix of the history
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


structure Levels (p : Setup l τ k) (M : Shape) (A : Locations n)
    (u : ℝ × ℕ) (m : ℕ) (B C a V δ : ℝ) : Prop where
  decay : ArcDecay p B a
  read : ArcRead p C a
  room : 0 < a
  cap : 8 ≤ C
  positive : 0 < u.1
  lower : max a (startingFloor p n B) ≤ u.1*l.val^m
  upper : u.1*l.val^m ≤ V
  space : GridSpace p M A u.1 δ m

lemma Levels.bounds (v : Levels p H₁ A u m₀ B C₆ a V δ)
    (rate : F = u.1*l.val^(m₀+q)) :
    max a (startingFloor p n B)*l.val^q ≤ F ∧ F ≤ V*l.val^q := by
  rw [rate,grow_left]
  exact ⟨mul_le_mul_of_nonneg_right v.lower (by positivity),
    mul_le_mul_of_nonneg_right v.upper (by positivity)⟩

lemma Levels.start (v : Levels p H₁ A u m₀ B C₆ a V δ)
    (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J)
    (s : IndexSet p A Y F q V₅)
    (count : M = meshSteps l (m₀+q) H₁)
    (rate : F = u.1*l.val^(m₀+q))
    (len : i + (m₀+q) = u.2) (fin : m₀+q = j+1)
    (P : Fin n → Label) (r : Fin n) :
    StationaryPath (firstPrice C₆ V m₀) B δ (weights 1 ((1/2)^j) r) path q V₅
      (towerMark l τ k H₁ u j A P r) := by
  obtain ⟨b,c⟩ := v.bounds rate
  rw [fin,steps_next] at count
  rw [fin,pow_succ] at rate
  apply start_here v.read v.room v.positive v.cap c (by omega : j ≤ m₀+q)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans b) path s count
    (by rw [rate];ring) (by omega) P r

set_option maxHeartbeats 1400000 in
theorem Levels.route (v : Levels p H₁ A u m₀ B C₆ a V δ)
    (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J)
    (s : IndexSet p A Y F q V₅)
    (count : M = meshSteps l (m₀+q) H₁)
    (rate : F = u.1*l.val^(m₀+q))
    (len : i + (m₀+q) = u.2) (h : m₀+q ≤ j+1) (z : j < u.2)
    (P : Fin n → Label) (r : Fin n) :
    StationaryPath (firstPrice C₆ V m₀) B δ (weights 1 ((1/2)^j) r) path q V₅
      (towerMark l τ k H₁ u j A P r) := by
  induction path generalizing q with
  | bare here =>
    exact v.start _ s count rate len (by omega) P r
  | @step i M β ε Y P' I J B' E U old he rad sq hs form source ad loss here ih =>
    rcases h.eq_or_lt with g|g
    · exact v.start _ s count rate len g P r
    obtain ⟨Z,edge⟩ := actual_edge form.2 form.1 source he rad sq
    have price : β = u.1*l.val^(m₀+(q+1)) := by
      rw [predecessor,← rate,mul_div_cancel₀ _ (by positivity)]
    have space : SpacedAt p (address (Cells.fine l M) A) (2*δ*(β/l.val)) := by
      rw [count,rate]
      exact v.space _ (Nat.le_add_right _ _)
    exact .push (ih (s.extend edge) (by rw [finer_grid,count]) price (by omega) (by omega))
      (ArcDecay.stage v.room v.decay (v.bounds rate).1 s edge space)

#print axioms Levels.bounds
#print axioms Levels.start
#print axioms Levels.route

end YMCS.Marked.XJ.Match.Compatible
