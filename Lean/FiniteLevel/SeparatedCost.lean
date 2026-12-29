import FusionGap
/-!
# Paying for all fields by part of the physical separation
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



namespace Separated


def decay (δ F : ℝ) := exp (-(δ*F/2))

lemma positive (δ F : ℝ) : 0 < decay δ F := exp_pos _

lemma compare_step (h : 0 < δ) (u : 2 ≤ l.val) (b : 0 < β/l.val) :
    decay δ β ≤ decay δ (β/l.val) ^ 2 := by
  have e : (2:ℝ) ≤ l.val := by exact_mod_cast u
  have q : 2 * (β/l.val) ≤ β := by
    calc
      _ ≤ l.val * (β/l.val) := mul_le_mul_of_nonneg_right e b.le
      _ = β := mul_div_cancel₀ _ (by positivity)
  unfold decay
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left q h.le]

lemma absorbs (u : ∀ j, 0 ≤ w j) (T : Finset (Fin n))
    (hw : ∀ j, w j ≤ exp (δ*F/16)) (hn : n ≤ 8)
    (h : 0 < δ) (b : 0 < F) (R : ℝ) :
    (∏ j ∈ T, w j) * (packetTotal n R * exp (-(δ*F))) ≤
      packetTotal n R * decay δ F := by
  have c : (T.card:ℝ) ≤ 8 := by
    exact_mod_cast (T.card_le_univ.trans (by simpa using hn : Fintype.card (Fin n) ≤ 8))
  have a : ∏ j ∈ T, w j ≤ exp (δ*F/2) := by
    refine (prod_le_prod (fun j _ => u j) (fun j _ => hw j)).trans ?_
    rw [prod_const,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right c (mul_pos h b).le]
  have z := total_pos n R
  refine (mul_le_mul_of_nonneg_right a (mul_nonneg z (exp_pos _).le)).trans_eq ?_
  rw [mul_left_comm,← exp_add,decay,show δ*F/2 + -(δ*F) = -(δ*F/2) by ring]

lemma halve (h : 0 < δ) (u : 2 ≤ l.val) (b : 0 < β/l.val)
    (a : decay δ (β/l.val) ≤ 1/2) : 2 * decay δ β ≤ decay δ (β/l.val) := by
  have e := compare_step h u b
  nlinarith only [e,mul_le_mul_of_nonneg_right a (positive δ (β/l.val)).le]

lemma decay_zero (h : 0 < δ) : Tendsto (decay δ) atTop (𝓝 0) := by
  have m := (tendsto_id.atTop_mul_const h).atTop_div_const (by norm_num : (0:ℝ) < 2)
  change Tendsto (fun x => exp (-(δ*x/2))) atTop (𝓝 0)
  simpa only [Function.comp_def,id_eq,mul_comm] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp m)

#print axioms positive
#print axioms compare_step
#print axioms absorbs
#print axioms halve
#print axioms decay_zero

end Separated
end YMCS.Marked.XJ.Match.Compatible
