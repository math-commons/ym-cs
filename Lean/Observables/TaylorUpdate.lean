import TaylorRead

/-!
# The full analytic correction on a physical step

The background series controls the signed average less the transported stationary field.
There is no separation condition on the sources in this theorem.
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

def JointRows (p : Setup l τ k) (E : Branch l M β τ P₁) (ε : ℝ)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ)
    (D : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M)))
    (q : Fin n → Site (Cells.fine l M)) : Prop :=
  exp 8 * (∑ i, SpatialCost.cost
    (BoundMarks.toll p.s₂ (TwoFields.corners l M) (q i)) (D i)) ≤ 1 ∧
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    ∃ (T : CoreForm E p.t u) (c : Fin n → ℂ),
    ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) = (w i:ℂ) * (BoundMarks.value p.s₂ ε X
        (fun j => (u j:ℂ)) (D i) + c i)

lemma center_word (P₀ : Vertices.Parameters)
    (T : CoreForm E₁ p.t u₁) (temp : P₀.t = ε) (width : P₀.δ = p.ε)
    (q : Fin n → Site (Cells.fine l M))
    (field : ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) = (w i:ℂ) * (BoundMarks.value p.s₂ ε X
        (fun j => (u₁ j:ℂ)) (D₄ i) + c₁ i)) (i : Fin n) :
    φ i (E₁.center (expPoint p.t u₁)) = (w i:ℂ) * c₁ i := by
  have org := Gibbs.origin (E:=Colour.Triple) (Free l M)
    (div_pos (P₀.tp.trans_le P₀.td) P₀.tp).le
  have y := field i 0 (by rwa [← temp,← width])
  rw [stationary,← temp,← BoundMarks.series p.s₂ P₀ (TwoFields.corners l M) D₄ q _ org,
    separate_zero,zero_add] at y
  exact y

set_option maxHeartbeats 1500000 in
theorem taylor_update
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a) (t : 0 < ε)
    (valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (r : JointRows p E₁ ε φ w D₄ q₄) (i : Fin n) :
    ∃ X : AbsoluteComposition.Series (AngleSlot M),
      SpatialCost.cost (BoundMarks.outgoing p.s₂ (TwoFields.corners l M) (q₄ i)) X ≤
        bill p.ε ε ∧
      ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ a : ∀ j, |u j| ≤ 1,
      averageMark U₁.cut (heat τ ε) J₀ φ i (expPoint p.t u) -
        φ i (E₁.center (expPoint p.t u)) =
          (w i:ℂ) * evaluate (MeanSeries.unitPoint u a) X := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨P,C,G,temp,width,ok,cost,sel⟩ := src
  obtain ⟨X,b,y⟩ := BoundMarks.output p.s₂ P (TwoFields.corners l M) D₄ q₄ G
    ⟨ok.tilt,ok.room⟩ cost ok.toTuning r.1 i
  refine ⟨X,by rw [temp,width] at b; exact b,?_⟩
  intro u hu a
  obtain ⟨T,c,field⟩ := r.2 u hu
  obtain ⟨d,z⟩ := sel u hu
  obtain ⟨org,scale⟩ := z T
  rw [temp,width] at org scale
  rw [to_complex] at scale
  rw [center_word P T temp width q₄ field i,
    read_correction h t hu T temp width ok cost r.1 valid a org scale field i]
  exact congrArg ((w i:ℂ) * ·)
    (y (fun j => (u j:ℂ)) (fun j => by simpa using a j)).symm

#print axioms center_word
#print axioms taylor_update

end YMCS.Marked.XJ.Match.Compatible
