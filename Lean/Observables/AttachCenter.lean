import AttachPlain

/-!
# The constant coefficient and the stationary lift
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
variable {Λ' Δ : Type}
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}



lemma separate_zero (i : Fin n) :
    separate W' a' P₀ w' i 0 = 0 := by
  refine (tsum_congr (g := fun _ : Δ => (0 : ℂ)) ?_).trans tsum_zero
  intro a
  have e : Vertices.Input.clip P₀ (0:Colour.Triple) = 0 := by simp [Vertices.Input.clip]
  have y : W'.coord a ⟨0,W'.count a⟩ 0 = 0 := by
    simpa using W'.unit a ⟨0,W'.count a⟩ 0
  have z : (∏ j, W'.coord a j (0:Colour.Triple)) = 0 := prod_eq_zero (mem_univ _) y
  simp [Vertices.Input.term,e,z]

lemma stationary (T : CoreForm E₁ p.t u₁) :
    Comparison.displaced T ε 0 = E₁.center (expPoint p.t u₁) := by
  rw [Comparison.displaced, Slice.offset_zero]
  exact Slice.still _

lemma lower_rate (a : Plain V' (Slice.anchor l M) D' v' σ)
    (h : r ≤ σ) : Plain V' (Slice.anchor l M) D' v' r := by
  refine ⟨a.nn,a.diam,fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (a.nn i)))
    (norm_nonneg _)).trans (a.cost i)

def MarkRows (p : Setup l τ k) {P : Field (Cells.fine l M) → ℝ} {E : Branch l M β τ P}
    {u : Slice.AngleSlot M → ℝ} (T : CoreForm E p.t u) (ε : ℝ)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ) (d : ℝ) : Prop :=
  ∀ Q : Vertices.Parameters, Q.t = ε → Q.δ = p.ε → Q.r = Slice.highRadius p.s₂ →
    ∃ (Δ : Type) (_ : Countable Δ) (W : Vertices.Input (Free l M) Δ Colour.Triple ℂ)
      (a : Δ → Fin n) (v : Δ → ℂ) (D : Δ → ℝ) (q : Fin n → Scaled l M)
      (σ R : ℝ) (c : Fin n → ℂ),
      Small W Q ∧ Placed W a (Slice.anchor l M) q D v σ ∧
      (∀ i j, i ≠ j → R ≤ dist (q i) (q j)) ∧ 0 ≤ σ ∧ σ ≤ rateOut p.s₂ ∧ 0 ≤ R ∧
      d ≤ σ*R ∧ (∀ i, ‖c i‖ ≤ 1) ∧ ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
        φ i (Comparison.displaced T ε X) = (w i:ℂ) * (separate W a Q v i X + c i)

#print axioms separate_zero
#print axioms stationary
#print axioms lower_rate

end YMCS.Marked.XJ.Match.Compatible
