import GroundTurn

/-!
# The finite-time error is nonnegative and decreases with the period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil
open MeasureTheory Torus.Rigid Cyclic
open Stress (leafLog bareList bare_valid)
variable {β : ℝ} {D : ℕ → ℝ} {N : Shape}

def residual (D X : ℕ → ℝ) (n : ℕ) := D n - n * log (X 0)

lemma residual_nn (h : Stress.TwoStep D X) (v : 2 ≤ n) : 0 ≤ residual D X n := by
  have a := log_le_log (pow_pos h.top _) (first_power h v 0)
  rw [log_pow,log_exp] at a
  exact sub_nonneg.mpr a

lemma residual_anti (h : Stress.TwoStep D X) (v : 2 ≤ m) (w : m ≤ n) :
    residual D X n ≤ residual D X m := by
  have b := Stress.normalize_sum h v
  have a := Stress.normalize_sum h (v.trans w)
  have r := hasSum_le (fun i => pow_le_pow_of_le_one
    (div_nonneg (h.1 i) h.top.le) ((div_le_one h.top).mpr (h.2.1 (Nat.zero_le i))) w) a b
  have u := log_le_log (div_pos (exp_pos _) (pow_pos h.top _)) r
  rw [log_div (exp_pos _).ne' (pow_pos h.top _).ne',log_exp,log_pow,
    log_div (exp_pos _).ne' (pow_pos h.top _).ne',log_exp,log_pow] at u
  exact u

lemma residual_upper (h : Stress.TwoStep D X) (v : 2 ≤ m) (w : m ≤ n) :
    D n ≤ n * log (X 0) + residual D X m := by
  exact sub_le_iff_le_add'.mp (residual_anti h v w)

theorem discrete_time (h : Stress.TwoStep D X) :
    Tendsto (fun n => D n / n) atTop (𝓝 (log (X 0))) := by
  have a : Tendsto (fun n : ℕ => residual D X 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b := a.const_add (log (X 0))
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n i
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n)),mul_comm]
    exact sub_nonneg.mp (residual_nn h i)
  filter_upwards [eventually_ge_atTop 2] with n i
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne',mul_comm (log _)]
  exact residual_upper h le_rfl i

#print axioms residual_nn
#print axioms residual_anti
#print axioms residual_upper
#print axioms discrete_time

end YMCS.Five.Exterior.Slab.AlongTime
