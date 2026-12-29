import GroundResidual

/-!
# The replicated top weight can only decrease relative to nine copies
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

lemma top_log_bound (b : 0 ≤ β) (k : ℤ) (v : 2 ≤ m) (w : 2 ≤ j) :
    log (bareList k β (3*m) (3*j) 0) ≤ 9 * log (bareList k β m j 0) := by
  refine le_of_tendsto_of_tendsto (discrete_time (bare_valid k _ _ b))
    ((discrete_time (bare_valid k _ _ b)).const_mul 9) ?_
  filter_upwards with n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (triple_space b k n v w) (Nat.cast_nonneg _)

theorem top_replicated (b : 0 ≤ β) (k : ℤ) (v : 2 ≤ m) (w : 2 ≤ j) :
    bareList k β (3*m) (3*j) 0 ≤ bareList k β m j 0 ^ 9 := by
  rw [← log_le_log_iff (bare_valid k _ _ b).top (pow_pos (bare_valid k _ _ b).top _),log_pow]
  norm_num
  exact top_log_bound b k v w

lemma enlarged_top (k : ℤ) (q : Mesh 1) :
    Stress.direct k (enlarged q) 0 ≤ Stress.direct k q 0 ^ 9 :=
  top_replicated (Stencil.beta_pos q).le k (q.counts 0) (q.counts 1)

theorem ground_cost_nn (k : ℤ) (q : Mesh 1) : 0 ≤ groundCost k q := by
  have b : log (Stress.direct k (enlarged q) 0) ≤ 9 * log (Stress.direct k q 0) :=
    top_log_bound (Stencil.beta_pos q).le k (q.counts 0) (q.counts 1)
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [b])

#print axioms top_log_bound
#print axioms top_replicated
#print axioms enlarged_top
#print axioms ground_cost_nn

end YMCS.Five.Exterior.Slab.AlongTime
