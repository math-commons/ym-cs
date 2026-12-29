import SignedFiveSoundGrid
/-! A simultaneous exponential weight to pay for any number of exceptional links. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Real Torus.Vacuum.Slice
variable {K : ℝ}

def extraFee (K s ρ : ℝ) (e : Site M × Axis) (W : Field M) :=
  1 + K * (Forest.score s e W * exp (-(s/2*ρ)))

def premium (K s ρ : ℝ) (W : Field M) := ∏ e, extraFee K s ρ e W

lemma fee_one (g : 0 ≤ K) (s ρ : ℝ) (W : Field M) (e : Site M × Axis) :
    1 ≤ extraFee K s ρ e W :=
  le_add_of_nonneg_right (mul_nonneg g (mul_nonneg (exp_pos _).le (exp_pos _).le))

lemma premium_one (g : 0 ≤ K) (s ρ : ℝ) (W : Field M) : 1 ≤ premium K s ρ W :=
  Finset.one_le_prod (fun e _ => fee_one g s ρ W e)

lemma premium_covers {s : ℝ} (p : 0 ≤ s) (g : 0 ≤ K) (ρ : ℝ) (W : Field M) :
    K^(rough W ρ).card ≤ premium K s ρ W := by
  rw [← prod_const]
  refine le_trans (b:=∏ e ∈ rough W ρ, extraFee K s ρ e W) ?_ ?_
  · refine prod_le_prod (fun _ _ => g) fun e v => ?_
    have a := (mem_filter.mp v).2
    rw [extraFee,Forest.score,← exp_add]
    refine (le_mul_of_one_le_right g (one_le_exp_iff.mpr ?_)).trans
      (le_add_of_nonneg_left zero_le_one)
    linarith only [mul_le_mul_of_nonneg_left a.le p]
  exact prod_le_prod_of_subset_of_one_le (subset_univ _)
    (fun e _ => zero_le_one.trans (fee_one g _ _ _ e)) (fun e _ _ => fee_one g _ _ _ e)

lemma premium_cont (K s ρ : ℝ) : Continuous (premium (M:=M) K s ρ) :=
  continuous_finsetProd _ fun e _ =>
    continuous_const.add (continuous_const.mul ((score_cont s e).mul continuous_const))

end YMCS.Marked.Shell.LocalPhase
end
