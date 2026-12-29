import TaylorUpdate
import LocalJetRead

/-!
# Spatial estimate of the two-label update for a genuine exact source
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

variable {φ : Fin 2 → Field (Cells.fine l M) → ℂ}
  {ψ : Fin 2 → Field M → ℂ} {w : Fin 2 → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin 2 → Ω → ℂ}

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
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin 2)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin 2 → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin 2} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin 2 → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin 2 → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin 2 → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

set_option maxHeartbeats 1500000 in
theorem pair_update (hl : 2 ≤ l.val)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a) (t : 0 < ε)
    (valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (r : JointRows p E₁ ε φ w D₄ q₄) :
    ∃ X : AbsoluteComposition.Series (AngleSlot M),
      SpatialCost.cost (BoundMarks.sitePrice (TwoFields.corners l M) p.s₂.r (q₄ 0)
        p.s₂.disk.data.pos.le) X ≤ 4 * exp (-((rateOut p.s₂ - p.s₂.r) *
          dist (scaledSite l (q₄ 1)) (scaledSite l (q₄ 0)))) * bill p.ε ε ∧
      ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ a : ∀ j, |u j| ≤ 1,
      pairAverage U₁.cut (heat τ ε) J₀ φ (expPoint p.t u) =
          (w 0:ℂ) * (w 1:ℂ) * evaluate (MeanSeries.unitPoint u a) X := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨P,C,G,temp,width,ok,cost,sel⟩ := src
  have r₀ : 0 ≤ rateOut p.s₂ - p.s₂.r := by
    have e : (2:ℝ) ≤ l.val := by exact_mod_cast hl
    rw [rateOut]
    nlinarith [p.s₂.disk.data.pos]
  obtain ⟨X,b,y⟩ := BoundMarks.joint_pair p.s₂ P (TwoFields.corners l M) D₄ q₄ G
    ⟨ok.tilt,ok.room⟩ cost ok.toTuning r.1 p.s₂.disk.data.pos.le r₀ (by ring)
  refine ⟨X,b.trans ?_,?_⟩
  · rw [← temp,← width,mul_comm (4:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    let j : Rows.Spare P := ⟨ok.tilt,ok.room⟩
    change (P.t / ((Rows.twice P j).u/2))^2 ≤ _
    have disk := Rows.uniform_disk P j
    change (P.t/(Rows.twice P j).u)^2 ≤ bill P.δ P.t at disk
    rw [div_div_eq_mul_div]
    exact (le_of_eq (by ring : (P.t * 2 / (Rows.twice P j).u)^2 =
      4 * (P.t / (Rows.twice P j).u)^2)).trans (mul_le_mul_of_nonneg_left disk (by norm_num))
  intro u hu a
  obtain ⟨T,c,field⟩ := r.2 u hu
  obtain ⟨d,z⟩ := sel u hu
  obtain ⟨org,scale⟩ := z T
  rw [temp,width] at org scale
  rw [to_complex] at scale
  rw [read_pair h t hu T temp width ok cost r.1 valid a org scale field]
  exact congrArg ((w 0:ℂ) * (w 1:ℂ) * ·)
    (y (fun j => (u j:ℂ)) (fun j => by simpa using a j)).symm

#print axioms pair_update

end YMCS.Marked.XJ.Match.Compatible
