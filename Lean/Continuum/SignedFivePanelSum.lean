import SignedFivePanel
/-! First-order quadrature survives sampling with a different accepted law at every point. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

variable {g₁ : ℝ → ℂ}

lemma panel_bound (a : Tangent q B f g) (y : WithinCell q g g₁ j) (v₁ : 0 ≤ B)
    (e : 0 < m) {i : ℕ} (u₁ : i < m) :
    ‖(f (checkpoint q m (i+1)) - f (checkpoint q m i)) -
      (hop q m:ℂ) * g₁ (checkpoint q m i)‖ ≤
      B * (2 / (m:ℝ))^2 + 2/(m:ℝ) * (2 / scaleCount q ^ j) := by
  have s₀ := checkpoint_in q e u₁.le
  have d₀ := a _ s₀ _ (checkpoint_in q e u₁)
  rw [checkpoint_move] at d₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((hop q m:ℂ) * g (checkpoint q m i)) _).trans
    (add_le_add (d₀.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hop_le q m) _) v₁)) ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
  exact mul_le_mul (hop_le q m) (y _ s₀) (norm_nonneg _) (by positivity)

lemma panel_sum (a : Tangent q B f g) (y : WithinCell q g g₁ j) (v₁ : 0 ≤ B) (e : 0 < m) :
    ‖f (beta 1 q.a) - f (hubBeta q) - finiteResponse q m g₁‖ ≤
      4*B / m + 4 / scaleCount q ^ j := by
  have z := sum_range_sub (fun i => f (checkpoint q m i)) m
  rw [checkpoint_start,checkpoint_end q e] at z
  rw [← z,finiteResponse,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i h₀ =>
    panel_bound a y v₁ e (mem_range.mp h₀)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have s₀ := count_positive q
  field_simp
  ring

end YMCS.Marked.Shell.LocalPhase
end
