import LateralDrift

/-!
# An explicit correction that makes the cube sequence eventually decreasing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

def corrected (β : ℝ) (k : ℤ) (r : ℕ) (M : ℝ) (t : ℕ) :=
  excessAt β k t t t + toll r M t

lemma toll_succ (r : ℕ) (M : ℝ) (t : ℕ) :
    toll r M (t+1) = toll r M t * exp (-stretch r M) := by
  unfold toll
  rw [show -(stretch r M*((t+1:ℕ):ℝ)) = -(stretch r M*t) + -stretch r M by push_cast;ring,
    exp_add,← mul_assoc]

lemma toll_zero (p : 0 < r) (q : 0 < M) : Tendsto (toll r M) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-stretch r M)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (stretch_pos p q)))
  have w := h.const_mul (15*log (r+1:ℝ))
  rw [mul_zero] at w
  refine w.congr fun t => ?_
  rw [← exp_nat_mul,toll,mul_comm (t:ℝ),neg_mul]

lemma Ready.reach_late (h : Ready β k r n M) (K : ℕ) :
    ∀ᶠ t in atTop, ∃ J, RangeCost β k r t J ∧ exp (stretch r M*t)*t ≤ (J:ℝ) ∧ K*t ≤ J := by
  have x : Tendsto (fun t : ℕ => distanceRate r M * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (distance_pos h.rank h.rate)
  have y : Tendsto (fun t : ℕ => exp (stretch r M * t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (stretch_pos h.rank h.rate))
  filter_upwards [eventually_ge_atTop n,x.eventually (eventually_ge_atTop 8),
    y.eventually (eventually_ge_atTop (K:ℝ))] with t a b c
  obtain ⟨J,g,u⟩ := h.all_times a b
  exact ⟨J,g,u,by exact_mod_cast ((mul_le_mul_of_nonneg_right c (Nat.cast_nonneg t)).trans u)⟩

theorem Ready.decrease (h : Ready β k r n M) :
    ∀ᶠ t in atTop, corrected β k r M (t+1) ≤ corrected β k r M t := by
  have d : 0 < 1-exp (-stretch r M) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (stretch_pos h.rank h.rate)))
  have y : Tendsto (fun t : ℕ => (t:ℝ)*(1-exp (-stretch r M))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const d
  filter_upwards [h.reach_late 2,y.eventually (eventually_ge_atTop 1)] with t g v
  obtain ⟨J,w,u,q⟩ := g
  have o : t+1 ≤ J := by have := w.floor;omega
  have a : (((t+1:ℕ):ℝ)-t) ≤ 1 := by simp
  have z := w.compare u le_rfl le_rfl le_rfl (Nat.le_succ t) (Nat.le_succ t)
    (Nat.le_succ t) o o o a a a
  have b := mul_le_mul_of_nonneg_right v (toll_nn r M t)
  rw [corrected,corrected,toll_succ]
  apply le_of_mul_le_mul_left _ (two_pos_nat w.floor)
  linarith only [z,b]

#print axioms toll_succ
#print axioms toll_zero
#print axioms Ready.reach_late
#print axioms Ready.decrease

end YMCS.Five.Exterior.Counts
