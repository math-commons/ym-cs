import ViewScalar

/-!
# The product estimate requires only an ordinary input field bound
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

def RecordedSource (p : Setup l τ k) (B : Branch l M β τ A₁) (E : Branch l M β τ P₁)
    (ε : ℝ) (J : Laws (Cells.fine l M)) (U : Comparison.Window l M) :=
  ExactSource p.s₂ E p.t p.c ε p.ε J.a ∧ p.s₂.r = p.s₁.r ∧
    Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U

def SpacedAt (p : Setup l τ k) (q : Fin n → Site (Cells.fine l M)) (d : ℝ) :=
  ∃ R : ℝ, 0 ≤ R ∧ d ≤ rateOut p.s₂ * R ∧
    ∀ i j, i ≠ j → R ≤ dist (scaledSite l (q i)) (scaledSite l (q j))

set_option maxHeartbeats 1600000 in
theorem ChartFields.tagged (y : ChartFields p q₄ φ w)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : RecordedSource p B₁ E₁ ε J₀ U₁)
    (t : 0 < ε) (pos : ∀ i, 0 < w i) (ok : Incoming φ w)
    (space : SpacedAt p q₄ d) (enter : Reenters p.t p.c Y₀) :
    TaggedAt U₁.cut (heat τ ε) J₀ Y₀ φ w d := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨L,lift⟩ := src.2.2.coordinates t p.room.live src.2.1
  obtain ⟨D,g⟩ := y.joint lift h.window.forms t pos (fun i => (ok i).2)
  obtain ⟨P,C,G,temp,width,ready,cost,sel⟩ := src.1
  obtain ⟨R,r,d₀,apart⟩ := space
  obtain ⟨f,u,b,eq⟩ := represented (p:=p) enter
  obtain ⟨T,c,field⟩ := g.2 u b
  obtain ⟨a,z⟩ := sel u b
  obtain ⟨org,scale⟩ := z T
  rw [temp,width] at org scale
  let q := TwoFields.corners l M
  let v := ScoreRows.Propagation.Conversion.coord (MeanSeries.unitPoint u a)
  have hv : ∀ i, ‖v i‖ ≤ 1 := fun _ => (MeanSeries.unitPoint u a).le _
  have plain := actual_plain p.s₂ q G v hv
  have row := TwoFields.joint_row p.s₂ q G cost ready.toTuning
  have sm := BoundMarks.small p.s₂ P q D q₄ ready.radius g.1
  have placed := BoundMarks.placed p.s₂ q D q₄
  let v' := fun i => (u i:ℂ)
  let k := TaylorLog.decorate BoundMarks.external v' (BoundMarks.repay p.s₂ q q₄)
  have paid : Placed (BoundMarks.high p.s₂ q D q₄) Prod.fst (Slice.anchor l M)
      (scaledSite l ∘ q₄) (BoundMarks.extent q q₄) k (rateOut p.s₂) := by
    refine ⟨placed.nn,placed.reach,fun i => ?_⟩
    have x : ‖k i‖ ≤ ‖BoundMarks.repay p.s₂ q q₄ i‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((Occurrence.character v' (fun j => by simpa [v'] using a j)).le _))
    exact (mul_le_mul_of_nonneg_right x (exp_pos _).le).trans (placed.cost i)
  have size (i : Fin n) : ‖c i‖ ≤ 1 := by
    have x := (ok i).1.2 (E₁.center (expPoint p.t u))
    rw [center_word P T temp width q₄ field i,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pos i).le] at x
    exact le_of_mul_le_mul_left (x.trans_eq (mul_one _).symm) (pos i)
  refine (join_rows h t b f eq T ⟨ready.tilt,ready.room⟩ row plain sm paid apart
    (rate_pos _).le r d₀ size temp width ok (fun i => (pos i).le) org scale ?_).1
  intro j X hx
  have xx : X ∈ Gibbs.box (Free l M) (P.δ/P.t) := by rwa [width,temp]
  unfold k
  rw [BoundMarks.series p.s₂ P q D q₄ _ xx,temp]
  exact field j X hx

#print axioms ChartFields.tagged

end YMCS.Marked.XJ.Match.Compatible
