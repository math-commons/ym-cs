import SingleOrder

/-!
# Real-time cooling of exterior heat traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

lemma elem_power {w : ℕ → ℝ} (a : ∀ i, 0 ≤ w i) (b : 1 ≤ s)
    (I : Finset ℕ) (p : ℕ) : elem (fun i => w i ^ s) p I ≤ elem w p I ^ s := by
  induction I using Finset.induction_on generalizing p with
  | empty =>
    cases p
    · simp [elem]
    simp [elem,zero_rpow (one_pos.trans_le b).ne']
  | @insert i I hi ih =>
    cases p with
    | zero => simp [elem]
    | succ p =>
      rw [elem_insert _ _ hi,elem_insert _ _ hi]
      apply (add_le_add (ih (p+1))
        (mul_le_mul_of_nonneg_left (ih p) (rpow_nonneg (a i) s))).trans
      rw [← mul_rpow (a i) (elem_nn a p I)]
      exact add_rpow_le_rpow_add (elem_nn a (p+1) I)
        (mul_nonneg (a i) (elem_nn a p I)) b

theorem cool (w : HeatList f X) (a : 0 < t) (b : 1 ≤ s) (p : ℕ) :
    u (thermal X (s*t)) p ≤ u (thermal X t) p ^ s := by
  have q := one_pos.trans_le b
  have d := thermal_list w a
  refine le_of_tendsto_of_tendsto' (u_limit (thermal_list w (mul_pos q a)) p)
    ((u_limit d p).rpow_const (.inr q.le)) fun j => ?_
  simpa only [thermal_power w] using elem_power d.nn b (range j) p

/-- The unnormalized elementary symmetric sum of the heat weights. -/
def wedge (f : ℝ → ℝ) (p : ℕ) (t : ℝ) :=
  coefficient (fun m => exp (f (m*t))) p

theorem normalized (w : HeatList f X) (a : 0 < t) (p : ℕ) :
    wedge f p t = (X 0 ^ t)^p * u (thermal X t) p := by
  rw [wedge,u,← scale_input]
  apply coefficient_agree
  intro m b _
  have hx := w.top
  rw [moments_eq w a b,mul_div_cancel₀ _ (by positivity : (X 0 ^ t)^m ≠ 0)]

lemma wedge_nn (w : HeatList f X) (a : 0 < t) (p : ℕ) : 0 ≤ wedge f p t := by
  rw [normalized w a]
  exact mul_nonneg (pow_nonneg (rpow_nonneg (w.1 _) _) _) (u_nn (thermal_list w a) _)

theorem wedge_cool (w : HeatList f X) (a : 0 < t) (b : t ≤ s) (p : ℕ) :
    wedge f p s ≤ wedge f p t ^ (s/t) := by
  have v := cool w a ((one_le_div a).mpr b) p
  rw [div_mul_cancel₀ _ a.ne'] at v
  have e := rpow_nonneg (w.1 0) t
  rw [normalized w (a.trans_le b),normalized w a,
    mul_rpow (pow_nonneg e _) (u_nn (thermal_list w a) _),
    ← rpow_natCast_mul e,mul_comm (p:ℝ),rpow_mul_natCast e,← rpow_mul (w.1 _),
    mul_div_cancel₀ _ a.ne']
  exact mul_le_mul_of_nonneg_left v (pow_nonneg (rpow_nonneg (w.1 _) _) _)

#print axioms elem_power
#print axioms cool
#print axioms normalized
#print axioms wedge_nn
#print axioms wedge_cool

end YMCS.Five.Exterior.OneSquare
