import RowHistory

/-!
# A coefficient test on physical histories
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


def RowTransport (κ G₀ δ E : ℝ) (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J)
    (L : Laws (Cells.fine l H₁)) (G : ℝ) (A : Locations n) (P : Fin n → Label) :=
  ∀ j : Fin n, ∃ (z : Fin n → ℂ) (ψ : Fin n → Field M → ℂ),
    RowPath κ G₀ δ (weights 1 E j) path 0
      ⟨Cells.fine l H₁,L,shifted (insertion l τ H₁ A P G j) z⟩ ψ

def RowsPass (D : Allowance S₀) (κ G₀ : ℝ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) :=
  let N := meshSteps l D.step M
  let F := u.1*l.val^D.step
  ∃ (H : Shape) (W : Laws H) (Y : Field N → ℝ) (I J : Laws N)
    (path : Ladder S₀.setup S₀.rate S₀.bound D.offset S₀.slope S₀.rate₀ W (u.2-D.step) F Y I J),
    RowTransport κ G₀ D.rate ((1/2)^j) path
      (fineLaw l τ k M u j) (u.1*l.val^j) A P

lemma RowsPass.passes {D₂ : Allowance S₀} {m : ℕ} (a : 1 ≤ κ) (b : 1 ≤ G₀)
    (s : Inner S₀.setup m) (t : Forest.Tall m (meshSteps l D₂.step M))
    (r : RowsPass D₂ κ G₀ M A P u j) : Passes D₂ κ G₀ M A P u j := by
  obtain ⟨H,W,Y,I,J,L,g⟩ := r
  refine ⟨H,W,Y,I,J,L,fun i => ?_⟩
  obtain ⟨z,ψ,h⟩ := g i
  exact ⟨z,ψ,h.carries (zero_le_one.trans a) (zero_le_one.trans b)
    (fun i => by unfold weights; split <;> positivity) s t⟩

lemma tall_stop {D₂ : Allowance S₀} {m : ℕ} (f : 0 < F)
    (w : 2*F*m ≤ D₂.lo) (h : ∀ᶠ u in band F, Offered D₂ M u) :
    Forest.Tall m (meshSteps l D₂.step M) := by
  haveI : (band F).NeBot := by unfold band; infer_instance
  have tend : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  obtain ⟨u,hu,room⟩ := ((tend.eventually (gt_mem_nhds (show F < 2*F by linarith))).and h).exists
  have a := room.1.floor
  rw [pow_zero,mul_one] at a
  have z : (m:ℝ) ≤ l.val^D₂.step := le_of_mul_le_mul_left
    ((w.trans a).trans (mul_le_mul_of_nonneg_right hu.le (by positivity))) (by positivity)
  have e : m ≤ l.val^D₂.step := by exact_mod_cast z
  intro i
  exact e.trans (Nat.le_mul_of_pos_left _ (M i).pos)

#print axioms RowsPass.passes
#print axioms tall_stop

end YMCS.Marked.XJ.Match.Compatible
