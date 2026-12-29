import ClassArc

/-!
# A single stationary decay estimate for orbit functions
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


/-- Uniform in the length of the interval, action and volume. Only real
stationary lifts occur. The test is restricted to fine enough endpoints. -/
def ArcDecay (p : Setup l τ k) (B a : ℝ) :=
  ∀ {M N : Shape} {Y : Field M → ℝ} {β : ℝ} {T : Field N → Field M} {d : ℕ},
    Arc p Y β T d → a*(l.val:ℝ)^d ≤ β →
    ∀ {n : ℕ} (A : Locations n) (i : Fin n) (f : Field M → ℂ) (r : ℝ), 0 ≤ r →
      OnOrbits p f → Rated p (address M A i) f r →
      Rated p (address N A i) (f ∘ T) (B*r/responseRate l^d)

lemma earlier_floor (z : 0 < a) (e : a*l.val^j ≤ β) (h : i ≤ j) :
    a*l.val^i ≤ β :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val) h) z.le).trans e

lemma ArcDecay.apply (a₀ : 0 < a) (x : ArcDecay p B a)
    (z : a*l.val^j ≤ β/l.val) (k : IndexSet p A B₁.output (β/l.val) j V₅)
    (e : ClassicalEdge p B₁ E₁ C₅) :
    DecayAlong p (address M A) C₅ V₅ j B := by
  intro i f g hf hg r hr w v hv
  obtain ⟨h,t,s⟩ := k.paths v hv
  obtain ⟨_,_,_,_,_,_,m⟩ := e.move
  refine ⟨h,?_⟩
  rw [t]
  exact x s (earlier_floor a₀ z (Nat.sub_le j _)) A i _ r hr (diff_orbits m e.center hf hg) w

theorem ArcDecay.stage (a₀ : 0 < a) (x : ArcDecay p B a)
    (z : max a (startingFloor p n B)*l.val^j ≤ β/l.val)
    (k : IndexSet p A B₁.output (β/l.val) j V₅)
    (e : ClassicalEdge p B₁ E₁ C₅)
    (h : SpacedAt p (address (Cells.fine l M) A) (2*δ*(β/l.val))) :
    StageData p E₁ (address (Cells.fine l M) A) C₅ V₅ j B δ := by
  rw [max_mul_of_nonneg _ _ (by positivity)] at z
  obtain ⟨b,u⟩ := max_le_iff.mp z
  refine ⟨?_,e.center,?_,h,u⟩
  · rw [align_marks]; exact k.now
  rw [align_marks]; exact x.apply a₀ b k e

#print axioms earlier_floor
#print axioms ArcDecay.apply
#print axioms ArcDecay.stage

end YMCS.Marked.XJ.Match.Compatible
