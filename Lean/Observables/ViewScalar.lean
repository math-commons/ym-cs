import ViewSaving

/-!
# Exact scalar bookkeeping in a signed step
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

def regularMarks (φ : Fin n → Field M → ℂ) :=
  ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i)

lemma Incoming.regular (h : Incoming ψ w) : regularMarks ψ := fun i =>
  ⟨⟨(h i).1.1,w i,(norm_nonneg _).trans ((h i).1.2 1),(h i).1.2⟩,(h i).2⟩

lemma Incoming.shiftBy (h : Incoming ψ w) (t : ∀ i, w i + ‖z i‖ ≤ w₁ i) :
    Incoming (shifted ψ z) w₁ := by
  intro i
  refine ⟨⟨(h i).1.1.sub measurable_const,fun V => ?_⟩,fun g V => ?_⟩
  · exact (norm_sub_le _ _).trans
      ((add_le_add_left ((h i).1.2 V) _).trans (t i))
  · rw [shifted,shifted,(h i).2]

lemma push_shift (hs : 0 ≤ s) (a : regularMarks φ) (Q : Comparison.Cut l M)
    (J : Laws (Cells.fine l M)) (V : Field M) (i : Fin n) (z : Fin n → ℂ) :
    markedPush Q s J (shifted φ z i) V =
      markedPush Q s J (φ i) V - z i * Q.applyK s J.a V := by
  unfold markedPush Comparison.Cut.applyK
  rw [← integral_const_mul,← integral_sub (Q.fiber hs (bounded_int J (a i).1) V)
    ((Q.fiber hs J.ia V).const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [shifted,Complex.real_smul]
    ring

def recentered (U : Comparison.Window l M) (s : ℝ) (J : Laws (Cells.fine l M))
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (z : Fin n → ℂ) (b : Fin n → ℝ)
    (i : Fin n) (V : Field M) :=
  truncateAt (b i) (averageMark U.cut s J φ i V - z i)

lemma recentered_ok (hs : 0 ≤ s) (h : J₀.Regular) (r : regularMarks φ)
    (b : ∀ i, 0 ≤ w i) : Incoming (recentered U₁ s J₀ φ z w) w := by
  intro i
  have a := U₁.closed (gauge_admitted (r i).1 (r i).2 h) hs
  have c := U₁.closed h.a hs
  have u : Measurable (fun V => averageMark U₁.cut s J₀ φ i V - z i) :=
    (a.meas.div c.meas).sub measurable_const
  refine ⟨⟨Measurable.ite (measurableSet_le u.norm measurable_const) u measurable_const,?_⟩,?_⟩
  · intro V
    unfold recentered truncateAt
    split
    · assumption
    · simpa using b i
  · intro g V
    unfold recentered averageMark markedPush
    rw [a.inv g V,c.inv g V]

lemma recentered_singles (hs : 0 ≤ s) (a : regularMarks φ)
    (h : U₁.cut.applyK s J₀.a Y₀ ≠ 0)
    (m : ∀ i, ‖averageMark U₁.cut s J₀ φ i Y₀ - z i‖ ≤ w i) (z₁ : Fin n → ℂ) :
    Singles U₁.cut s J₀ Y₀ (shifted φ (z+z₁))
      (shifted (recentered U₁ s J₀ φ z w) z₁) := by
  intro i
  rw [push_shift hs a,shifted,recentered,truncateAt,if_pos (m i),averageMark,
    sub_mul,sub_mul,div_mul_cancel₀ _ h,Pi.add_apply]
  ring

#print axioms Incoming.regular
#print axioms Incoming.shiftBy
#print axioms push_shift
#print axioms recentered_ok
#print axioms recentered_singles

end YMCS.Marked.XJ.Match.Compatible
