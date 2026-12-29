import PacketIntegral

/-!
# Geometric growth in grid depth is allowed before the spatial exponential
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


def stepSeries (l : ℕ+) (H K : ℝ) (j : ℕ) := H^(j+1) * exp (-(K*l.val^j))

lemma stepSeries_nonneg (l : ℕ+) (h : 0 ≤ G₀) (K : ℝ) (j : ℕ) :
    0 ≤ stepSeries l G₀ K j := by unfold stepSeries; positivity

lemma stepSeries_summable (a : 1 < l.val) (h : 0 ≤ G₀) (k : 0 < κ) :
    Summable (stepSeries l G₀ κ) := by
  have e : (1:ℝ) < l.val := by exact_mod_cast a
  have t := (tendsto_pow_atTop_atTop_of_one_lt e).const_mul_atTop
    (show 0 < κ*((l.val:ℝ)-1) by exact mul_pos k (sub_pos.mpr e))
  have v := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)).const_mul G₀
  rw [mul_zero] at v
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [v.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j o
  have u := mul_le_mul_of_nonneg_right o.le (stepSeries_nonneg l h κ j)
  rw [Real.norm_of_nonneg (stepSeries_nonneg _ h _ _),
    Real.norm_of_nonneg (stepSeries_nonneg _ h _ _)]
  refine le_trans (le_of_eq ?_) u
  simp only [stepSeries,Function.comp_apply]
  rw [mul_mul_mul_comm,← exp_add,pow_succ G₀ (j+1),pow_succ (l.val:ℝ)]
  ring_nf

def tagRates (K H : ℝ) (w : Fin n → ℝ) (j : ℕ) (i : Fin n) :=
  K * H^j * w i

lemma tagRates_pos (a : 0 ≤ κ) (e : 0 ≤ G₀) (u : ∀ i, 0 ≤ w i) (j : ℕ) :
    ∀ i, 0 ≤ tagRates κ G₀ w j i :=
  fun i => mul_nonneg (mul_nonneg a (pow_nonneg e _)) (u i)

lemma tagRates_le (a : 0 ≤ κ) (e : 1 ≤ G₀) (u : ∀ i, 0 ≤ w i) (j : ℕ) :
    ∀ i, tagRates κ G₀ w j i ≤ tagRates κ G₀ w (j+1) i := by
  intro i
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e (by omega : j ≤ j+1)) a) (u i)

lemma tag_product (a : 1 ≤ κ) (e : 1 ≤ G₀) (u : ∀ i, 0 ≤ w i)
    (T : Finset (Fin n)) (j : ℕ) :
    (∏ i ∈ T, tagRates κ G₀ w j i) ≤ κ^n * (G₀^n)^j * ∏ i ∈ T, w i := by
  rw [← pow_mul,mul_comm n j,pow_mul,← mul_pow]
  simp only [tagRates,prod_mul_distrib,prod_const]
  rw [← mul_pow κ (G₀^j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le a (one_le_pow₀ e))
    ((card_le_univ T).trans_eq (Fintype.card_fin _))) (prod_nonneg (fun i _ => u i))

#print axioms stepSeries_nonneg
#print axioms stepSeries_summable
#print axioms tagRates_pos
#print axioms tagRates_le
#print axioms tag_product

end YMCS.Marked.XJ.Match.Compatible
