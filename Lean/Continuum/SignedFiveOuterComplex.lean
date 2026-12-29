import SignedFiveOuterParts
import SignedFiveReanchor
/-! Complex bounded products in fixed translated boxes. -/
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

variable {z : Fin n → Site N} {v : Fin n → Probe} {H : Fin n → Field N → ℂ}

def OuterBoxes (k : ℤ) (l c : ℝ) (r n j : ℕ) (q : Mesh 1) :=
  ∀ (H : Fin n → Field q.sides → ℂ) (z : Fin n → Site q.sides),
    (∀ i, Box r (shiftedTo (z i) (H i))) → ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      ‖outerMoment (beta 1 q.a) k t (productAt H)‖ ≤ q.a^(j+1)

lemma spare_power (L : Period) (B : ℝ) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, B*q.a^(j+1+1) ≤ q.a^(j+1) := by
  have v := (spacing L).const_mul B
  rw [mul_zero] at v
  filter_upwards [v.eventually (gt_mem_nhds zero_lt_one)] with q a
  rw [pow_succ _ (j+1),mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg q.pos.le _) a.le

theorem outer_boxes (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (b : 0 < r) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, OuterBoxes k l c r n j q := by
  filter_upwards [inserted_global k h p y (show 2 ≤ r+1 by omega) (j+1) n,
    spare_power L (4^n) j] with q z₀ g H z a t e
  rw [productAt_eq H z,outer_parts a]
  refine (norm_sum_le _ _).trans (le_trans ?_ g)
  rw [← blend_norm,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,together_value]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact z₀ _ _ e _ (anchorSet_le _) (fun i _ =>
    together_local (fun j => mask_local (a j) (x j) 2) i)

end YMCS.Marked.Shell.LocalPhase
end
