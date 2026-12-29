import HighCost

/-!
# A one-field analytic hypothesis with no auxiliary variables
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


open YMCS.Torus.Vacuum.Slice (HighSeries)
open YMCS.SpatialCost (cost)
open YMCS.Torus.Vacuum.Slice.HighMarks (value)
variable {w₁ : Fin n → ℝ}

def AnalyticAt (p : Setup l τ k) {P : Field (Cells.fine l M) → ℝ} {E : Branch l M β τ P}
    {u : Slice.AngleSlot M → ℝ} (T : CoreForm E p.t u) (ε : ℝ)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ) (d : ℝ) : Prop :=
  ∃ (σ R : ℝ) (hσ : 0 ≤ σ) (q : Fin n → Scaled l M)
    (A : Fin n → HighSeries l M) (c : Fin n → ℂ),
    σ ≤ rateOut p.s₂ ∧ 0 ≤ R ∧ d ≤ σ*R ∧
    (∀ i j, i ≠ j → R ≤ dist (q i) (q j)) ∧ (∀ i, ‖c i‖ ≤ 1) ∧
    exp 8 * (∑ i, cost (Slice.HighMarks.toll hσ (q i)) (A i)) ≤ 1 ∧
    ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) =
        (w i:ℂ) * (Slice.HighMarks.value p.s₂ ε X (A i) + c i)

theorem AnalyticAt.rows {T : CoreForm E₁ p.t u₁} (m : AnalyticAt p T ε φ w d) :
    MarkRows p T ε φ w d := by
  obtain ⟨σ,R,hσ,q,A,c,h,r,t,e,b,a,y⟩ := m
  intro Q temp width rad
  refine ⟨Slice.HighMarks.Letter l M n,inferInstance,Slice.HighMarks.high p.s₂ A q σ,
    Prod.fst,Slice.HighMarks.repay q σ,Slice.HighMarks.extent q,q,σ,R,c,
    Slice.HighMarks.small p.s₂ Q A q hσ rad a,
    Slice.HighMarks.placed p.s₂ A q,e,hσ,h,r,t,b,?_⟩
  intro i X hx
  have z : X ∈ Gibbs.box (Free l M) (Q.δ/Q.t) := by rwa [temp,width]
  rw [Slice.HighMarks.series p.s₂ Q A q _ z,temp]
  exact y i X hx

def AnalyticStep (p : Setup l τ k) (E : Branch l M β τ P₁) (ε : ℝ)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w w₁ : Fin n → ℝ) (d : ℝ) :=
  ∀ u : Slice.AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    ∃ T : CoreForm E p.t u, AnalyticAt p T ε φ w d ∧
    ∀ i, ‖φ i (E.center (expPoint p.t u))‖ + w i * bill p.ε ε ≤ w₁ i

lemma AnalyticStep.rows (a : AnalyticStep p E₁ ε φ w w₁ d) : RowsAt p E₁ ε φ w w₁ d := by
  intro u b
  obtain ⟨T,h,g⟩ := a u b
  exact ⟨⟨T,h.rows⟩,g⟩

#print axioms AnalyticAt.rows
#print axioms AnalyticStep.rows

end YMCS.Marked.XJ.Match.Compatible
