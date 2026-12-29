import PriceSub
import PriceRound
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

def approximation (a w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) :=
  fun i => - delivered a w g k (testCube a R i) / (a i*(roundSize R (a i)).val)^3

lemma Profile.approx (h : Profile a w g k f)
    (p : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) (t : 0 < R) :
    Tendsto (approximation a w g k R) atTop (𝓝 (-f (refPeriod R)/R^3)) := by
  have b := round_limit p v t
  have q := ((h.2 (refPeriod R) (fun _ => t)).2.comp b).neg
  have u := (vol_limit a (refPeriod R)).comp b
  have e : Tendsto (fun i => (a i*(roundSize R (a i)).val)^3) atTop (𝓝 (R^3)) := by
    simpa only [massVol,sides,Function.comp_def,testCube,refPeriod,cube,pow_succ,pow_zero,
      one_mul] using u
  exact q.div e (by positivity)

lemma bound_difference {x y z C T : ℝ} (h : 0 < R)
    (t : R ≤ T) (v : 0 ≤ C) (e : z = x+T^3*y)
    (b : 0 ≤ z) (u : z ≤ C*(T*T+T*T+T*T)) :
    dist y (-x/T^3) ≤ 3*C/R := by
  have a := h.trans_le t
  rw [Real.dist_eq,sub_eq_add_neg,neg_div,neg_neg,show y+x/T^3=(y*T^3+x)/T^3 by field_simp]
  rw [mul_comm y,add_comm,← e,abs_of_nonneg (by positivity)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) h t)
  rw [div_le_div_iff₀ (by positivity) a]
  exact (mul_le_mul_of_nonneg_right u a.le).trans_eq (by ring)

end
end YMCS.Torus.ObservationGrid
