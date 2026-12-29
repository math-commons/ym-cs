import SingleVolume

/-!
# One scalar from the heat readings at integer times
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

open LimitRank

/-- Multiplying by the degree to its own power simplifies the threshold. -/
def score (f : ℝ → ℝ) (p : ℕ) (t : ℝ) :=
  (p:ℝ)^p * coefficient (fun m => exp (f (m*t) - m*f t)) p

theorem score_shift (f : ℝ → ℝ) (z : ℝ) (p : ℕ) (t : ℝ) :
    score (fun s => f s - s*z) p t = score f p t := by
  unfold score
  congr 2
  funext i
  ring_nf

theorem score_wedge (f : ℝ → ℝ) (p : ℕ) (t : ℝ) :
    score f p t = ((p:ℝ) / exp (f t))^p * wedge f p t := by
  have e (j : ℕ) : exp (f (j*t) - j*f t) =
      (1 / exp (f t))^j * exp (f (j*t)) := by
    rw [exp_sub,exp_nat_mul,div_pow,one_pow]
    ring
  simp_rw [score,wedge,e,scale_input]
  rw [← mul_assoc,← mul_pow,mul_one_div]

theorem score_thermal (w : HeatList f X) (i : 0 < t) (p : ℕ) :
    score f p t = ((p:ℝ) / mass (thermal X t))^p * u (thermal X t) p := by
  rw [score_wedge,normalized w i,← mul_assoc,← mul_pow,mass,(thermal_sum w i).tsum_eq]
  congr 2
  rw [div_div_eq_mul_div]
  ring

lemma restore (w : HeatList f X) (i : 0 < t) (q : 0 < p)
    (a : score f p t < 1) :
    mass (thermal X t) ≤ p ∧ u (thermal X t) p ≤ score f p t := by
  have e : (0:ℝ) < p := by exact_mod_cast q
  have d := thermal_list w i
  have b := one_pos.trans_le (mass_one d)
  refine unscale d q ?_ a ?_
  · rw [score_thermal w i]
    exact mul_nonneg (by positivity) (u_nn d p)
  rw [score_thermal w i,← mul_assoc,← mul_pow,div_mul_div_cancel₀ e.ne',div_self b.ne',
    one_pow,one_mul]

def seed (F : Box) (p : ℕ) := score (fun t => F t (1/2) (1/2)) p (1/4)

theorem price_bound (a : Trace F) (q : 0 < p) (d : seed F p < 1) :
    price F ≤ 2 * log p := by
  have i : (0:ℝ) < 1/2 := by norm_num
  have j : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨X,w⟩ := a.lists i i
  have e := log_le_log (one_pos.trans_le (mass_one (thermal_list w j))) (restore w j q d).1
  rw [log_mass w j] at e
  have b := log_mass_nn w i
  unfold price
  linarith only [b,e]

theorem score_adjusted (F : Box) (p : ℕ) (t x y : ℝ) :
    score (fun s => adjusted F s x y) p t = score (fun s => F s x y) p t := by
  have e : (fun s => adjusted F s x y) =
      (fun s => F s x y - s*(Slab.AlongTime.Pressure.pressure F*x*y)) := by
    funext s
    unfold adjusted excess
    ring
  rw [e,score_shift]

#print axioms score_shift
#print axioms score_wedge
#print axioms score_thermal
#print axioms restore
#print axioms price_bound
#print axioms score_adjusted

end YMCS.Five.Exterior.OneSquare
