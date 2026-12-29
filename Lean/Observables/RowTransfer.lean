import AttachChart

/-!
# The next field is a bounded extension of the true signed average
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


variable {w₁ : Fin n → ℝ}

def truncateAt (b : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ b then z else 0

def transferred (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M))
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ) (i : Fin n) (V : Field M) :=
  truncateAt (w i) (averageMark Q s J φ i V)

lemma incoming_next (U : Comparison.Window l M) (hs : 0 ≤ s) (reg : J₀.Regular)
    (e : Incoming φ w) (nn : ∀ i, 0 ≤ w i) (u : ∀ i, 0 ≤ w₁ i) :
    Incoming (transferred U.cut s J₀ φ w₁) w₁ := by
  intro i
  have b : Bounded (φ i) := ⟨(e i).1.1,w i,nn i,(e i).1.2⟩
  have a := U.closed (gauge_admitted b (e i).2 reg) hs
  have c := U.closed reg.a hs
  have z : Measurable (averageMark U.cut s J₀ φ i) := a.meas.div c.meas
  refine ⟨⟨Measurable.ite (measurableSet_le z.norm measurable_const) z measurable_const,?_⟩,?_⟩
  · intro V
    unfold transferred truncateAt
    split
    · assumption
    · simpa using u i
  · intro g V
    unfold transferred averageMark markedPush
    rw [a.inv g V,c.inv g V]

def RowsAt (p : Setup l τ k) (E : Branch l M β τ P₁) (ε : ℝ)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w w₁ : Fin n → ℝ) (d : ℝ) :=
  ∀ u : Slice.AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    (∃ T : CoreForm E p.t u, MarkRows p T ε φ w d) ∧
    ∀ i, ‖φ i (E.center (expPoint p.t u))‖ + w i * bill p.ε ε ≤ w₁ i

theorem rows_step (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a)
    (t : 0 < ε) (inside : ∀ V : Field M, Forest.flat p.r₀ V → Reenters p.t p.c V)
    (e : Incoming φ w) (nn : ∀ i, 0 ≤ w i) (m : RowsAt p E₁ ε φ w w₁ d) :
    ConditionalStep U₁.cut (heat τ ε) p.r₀ J₀ φ
      (transferred U₁.cut (heat τ ε) J₀ φ w₁) w d := by
  intro V hv
  have enter := inside V hv
  obtain ⟨g,u,b,y⟩ := represented (p:=p) enter
  obtain ⟨⟨T,a⟩,pr⟩ := m u b
  obtain ⟨pack,err⟩ := mark_chart h src t b g y T e nn a
  refine ⟨fun i => ?_,pack⟩
  have l : ‖averageMark U₁.cut (heat τ ε) J₀ φ i V‖ ≤ w₁ i := by
    have q := err i
    rw [norm_sub_rev] at q
    exact (norm_le_norm_add_norm_sub _ _).trans ((add_le_add_right q _).trans (pr i))
  rw [transferred,truncateAt,if_pos l,averageMark,div_mul_cancel₀ _ (cut_live h enter)]

#print axioms incoming_next
#print axioms rows_step

end YMCS.Marked.XJ.Match.Compatible
