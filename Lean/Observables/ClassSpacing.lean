import ViewTests
import LiftCorner

/-!
# Physical separation supplies the required spatial discount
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


lemma physical_space (a : 0 < F) (t : 0 < t₀) (c : ClearAt (periods M F,A) t₀)
    (h : G ≤ 2*(F*l.val^j)) (b : 32 ≤ t₀*G) (g : 0 < G)
    (x : δ ≤ rateOut p.s₂/32*t₀) :
    SpacedAt p (address (Cells.fine l (meshSteps l j M)) A) (2*δ*G) := by
  refine ⟨t₀*G/16,by positivity,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right x g.le]
  intro i k e
  have low : ClearAt (periods (Cells.fine l (meshSteps l j M)) (F*l.val^(j+1)),A) t₀ := by
    rwa [← steps_next,same_periods]
  have z := snapped_gap (by positivity) low e
  rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),one_div,inv_mul_eq_div]
  have l₀ : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  apply (le_div_iff₀ (by positivity)).mpr
  rw [pow_succ] at z
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ t₀*l.val by positivity)
  have b' := mul_le_mul_of_nonneg_right b (show 0 ≤ (l.val:ℝ) by positivity)
  linarith only [h',b',l₀,z]

lemma align_marks (l : ℕ+) (M : Shape) (A : Locations n) :
    parent l M ∘ address (Cells.fine l M) A = address M A :=
  funext (address_parent l M A)

def GridSpace (p : Setup l τ k) (M : Shape) (A : Locations n) (x δ : ℝ) (h : ℕ) :=
  ∀ j, h ≤ j → SpacedAt p (address (Cells.fine l (meshSteps l j M)) A)
    (2*δ*(x*l.val^j))

theorem grid_space (a : 0 < F) (t : 0 < t₀) (c : ClearAt (periods M F,A) t₀)
    (v : Available S₀ M A F (rateOut S₀.setup.s₂/32) (32/t₀) D₂) :
    ∀ᶠ u in band F, GridSpace S₀.setup M A u.1 D₂.rate D₂.step := by
  obtain ⟨d,z,y,w⟩ := v.2.1
  have clear : ClearAt (periods M F,A) (max d t₀) := by
    rcases max_choice d t₀ with e|e
    · rwa [e]
    rwa [e]
  have q : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  filter_upwards [v.2.2,q.eventually (lt_mem_nhds a),
    q.eventually (gt_mem_nhds (show F < 2*F by linarith))] with u o h g j e
  have k : D₂.lo ≤ u.1*l.val^D₂.step := by simpa using o.1.floor
  have b : 32/t₀ ≤ u.1*l.val^j :=
    (v.1.trans k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val) e) h.le)
  have m : 0 < rateOut S₀.setup.s₂ := Slice.rate_pos _
  apply physical_space a (lt_max_of_lt_right t) clear _ _ (by positivity)
    (w.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right g.le (by positivity)
  · rw [mul_comm]
    exact (div_le_iff₀ t).mp b |>.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

#print axioms physical_space
#print axioms align_marks
#print axioms grid_space

end YMCS.Marked.XJ.Match.Compatible
