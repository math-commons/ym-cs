import PacketBound

/-!
# Common shifts at the top of the marked segment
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


lemma raw_nil (I : Laws M) (ψ : Fin n → Field M → ℂ) (h : I.trace ≠ 0) :
    ‖raw I ψ ∅‖ = 1 := by
  simp only [raw,Laws.normalizedProbe,Laws.probe,prod_empty,one_mul]
  change ‖I.trace/I.trace‖ = 1
  rw [div_self h,norm_one]

lemma absorb_constant (a : 0 ≤ x) (u : ∀ i, 0 ≤ w i)
    {T : Finset (Fin n)} (h : T.Nonempty) :
    (∏ i ∈ T, w i) * x ≤ ∏ i ∈ T, ((1+x)*w i) := by
  rw [prod_mul_distrib,prod_const,mul_comm]
  have e : x ≤ (1+x)^(T.card) :=
    (le_add_of_nonneg_left one_pos.le).trans (le_self_pow₀ (by linarith : 1 ≤ 1+x)
      (card_pos.mpr h).ne')
  exact mul_le_mul_of_nonneg_right e (prod_nonneg (fun i _ => u i))

def Transported (κ G₀ δ E : ℝ) (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J)
    (L : Laws (Cells.fine l H₁)) (G : ℝ) (A : Locations n) (P : Fin n → Label) :=
  ∀ j : Fin n, ∃ (z : Fin n → ℂ) (ψ : Fin n → Field M → ℂ),
    Carries κ G₀ δ (weights 1 E j) path 0
      ⟨Cells.fine l H₁,L,shifted (insertion l τ H₁ A P G j) z⟩ ψ

theorem Transported.close {L : Laws (Cells.fine l H₁)}
    (r₀ : Transported κ G₀ δ E path L G A P)
    (trace : L.trace ≠ 0) (pos : 0 ≤ E)
    (e : 1 < l.val) (z : 0 < ρ) (a : 1 ≤ G₀) (b : 1 ≤ κ)
    (h : 0 < δ) (d : δ ≤ reduced l ρ/8) (y : 0 < r)
    (v : PacketRoom p A₀ C R δ r 0 M F) (g : F ≤ D₁) :
    ShiftEstimate L G τ A P (1+finalCost n l G₀ κ R δ r D₁) E := by
  intro j
  obtain ⟨c,ψ,t⟩ := r₀ j
  refine ⟨c,fun T => ?_⟩
  rcases eq_empty_or_nonempty T with rfl|u
  · rw [raw_nil _ _ trace,prod_empty]
  have o : ∀ i, 0 ≤ weights 1 E j i := by intro i; unfold weights; split <;> simp [pos]
  have t₁ := t.bound e z a b h d y o T v g
  refine t₁.trans ((absorb_constant (finalCost_pos (zero_le_one.trans a)
    (zero_le_one.trans b) n l R δ r D₁) o u).trans_eq ?_)
  simp only [weights,one_mul]

#print axioms raw_nil
#print axioms absorb_constant
#print axioms Transported.close

end YMCS.Marked.XJ.Match.Compatible
