import LateralRegion

/-!
# An exponentially large spatial range from one fixed transfer time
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

def distanceRate (r : ℕ) (M : ℝ) := (r:ℝ)*M/(log (fee r ^ 2)+1)
def depthAt (r : ℕ) (M : ℝ) (t : ℕ) := ⌊distanceRate r M * t⌋₊
def farCount (r : ℕ) (M : ℝ) (t : ℕ) := 2^(depthAt r M t)*t

lemma fee_log (r : ℕ) : 0 ≤ log (fee r ^ 2) := log_nonneg (one_le_pow₀ (fee_one _))

lemma distance_pos (p : 0 < r) (q : 0 < M) : 0 < distanceRate r M :=
  div_pos (by positivity) (by linarith [fee_log r])

lemma depth_paid (p : 0 < r) (q : 0 < M) (a : 2 ≤ t) :
    (fee r ^ 2)^(depthAt r M t) * budget r M t < 1 := by
  let d := depthAt r M t
  have v : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have x : (d:ℝ) ≤ distanceRate r M * t := Nat.floor_le
    (mul_nonneg (distance_pos p q).le v.le)
  have u : distanceRate r M * (log (fee r ^ 2)+1) = (r:ℝ)*M :=
    div_mul_cancel₀ _ (by linarith [fee_log r])
  have b := mul_le_mul_of_nonneg_right x (fee_log r)
  have y : (d:ℝ)*log (fee r ^ 2) + -(r:ℝ)*M*t < 0 := by
    linarith only [b,congrArg (· * (t:ℝ)) u,mul_pos (distance_pos p q) v]
  have h : (fee r ^ 2)^d * exp (-(r:ℝ)*M*t) < 1 := by
    have m := exp_lt_one_iff.mpr y
    rwa [exp_add,exp_nat_mul,exp_log (pow_pos (fee_pos _) _)] at m
  rw [budget,← mul_div_assoc,div_lt_iff₀ (pow_pos (fee_pos _) _),one_mul]
  exact h.trans_le (one_le_pow₀ (fee_one _))

lemma far_ge (r : ℕ) (M : ℝ) (t : ℕ) : t ≤ farCount r M t :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem Ready.lateral (h : Ready β k r n M) (a : x ∈ Set.Icc n (farCount r M (2^i*n)))
    (b : y ∈ Set.Icc n (farCount r M (2^i*n))) :
    Lattice.error β k (2^i*n) x y ≤ log (r+1:ℝ) := by
  have v : n ≤ 2^i*n := Nat.le_mul_of_pos_left _ (by positivity)
  have p := h.floor.trans v
  have e := depth_paid h.rank h.rate p
  have g := Counts.lateral h.nn v p (budget_pos _ _ _).le (iterate h i) _ e
  have w := Set.Icc_subset_Icc (le_refl n) (contains r (farCount r M (2^i*n)))
  have d := mass_le (valid (bare_valid k x y h.nn) p) (Nat.succ_pos r)
    ((g x (w a) y (w b)).trans e.le)
  rw [identify h.nn k p,Nat.cast_succ] at d
  exact (le_log_iff_exp_le (by positivity)).mpr d

#print axioms fee_log
#print axioms distance_pos
#print axioms depth_paid
#print axioms far_ge
#print axioms Ready.lateral

end YMCS.Five.Exterior.Counts
