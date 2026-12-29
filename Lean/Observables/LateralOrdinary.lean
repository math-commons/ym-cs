import LateralSlope

/-!
# Exponential reach for each integer time with an explicit rate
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

def stretch (r : ℕ) (M : ℝ) := log 2 * distanceRate r M / 4

lemma stretch_pos (p : 0 < r) (q : 0 < M) : 0 < stretch r M :=
  div_pos (mul_pos (log_pos (by norm_num)) (distance_pos p q)) (by norm_num)

lemma far_lower (p : 0 < r) (q : 0 < M) (a : t ≤ 2*s)
    (b : 8 ≤ distanceRate r M * t) :
    exp (stretch r M * t) * t ≤ (farCount r M s:ℝ) := by
  have h := Nat.lt_floor_add_one (distanceRate r M * s)
  have v : (t:ℝ) ≤ 2*s := by exact_mod_cast a
  have z : 1 + distanceRate r M * t / 4 ≤ (depthAt r M s:ℝ) := by
    unfold depthAt
    linarith only [h,b,mul_le_mul_of_nonneg_left v (distance_pos p q).le]
  have w : 2 * exp (stretch r M*t) ≤ (2:ℝ)^(depthAt r M s) := by
    have d := exp_le_exp.mpr (mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<2)).le)
    rw [show (1+distanceRate r M*t/4)*log 2 = log 2 + stretch r M*t by unfold stretch;ring,
      exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at d
    exact d
  unfold farCount
  push_cast
  calc
    _ ≤ exp (stretch r M*t)*(2*s) := mul_le_mul_of_nonneg_left v (exp_pos _).le
    _ = (2*exp (stretch r M*t))*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity)

lemma RangeCost.raise (g : RangeCost β k r t J) (a : t ≤ s) (b : s ≤ J) :
    RangeCost β k r s J := by
  refine ⟨g.nn,g.floor.trans a,b,g.corner,fun x u y v => ?_⟩
  exact (Lattice.error_anti g.nn g.floor a k x y).trans
    (g.mass x ⟨a.trans u.1,u.2⟩ y ⟨a.trans v.1,v.2⟩)

theorem Ready.all_times (h : Ready β k r n M) (a : n ≤ t)
    (b : 8 ≤ distanceRate r M * t) :
    ∃ J, RangeCost β k r t J ∧ exp (stretch r M*t)*t ≤ (J:ℝ) := by
  obtain ⟨i,u,v⟩ := dyadic_cover h.floor a
  have d := far_lower h.rank h.rate v.le b
  have c := one_le_exp_iff.mpr (mul_nonneg (stretch_pos h.rank h.rate).le (Nat.cast_nonneg t))
  exact ⟨_,(h.range i).raise u (Nat.cast_le.mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg t) c).trans d)),d⟩

#print axioms stretch_pos
#print axioms far_lower
#print axioms RangeCost.raise
#print axioms Ready.all_times

end YMCS.Five.Exterior.Counts
