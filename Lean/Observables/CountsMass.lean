import CountsRate

/-!
# Dyadic mass and trace slack at fixed mesh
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

open Slab.AlongTime.Lattice (error)

lemma identify (v : 0 ≤ β) (k : ℤ) (p : 2 ≤ t) (x y : ℕ) :
    mass (weights (bareList k β x y) t) = exp (error β k t x y) := by
  have g := bare_valid k x y v
  rw [Lattice.error,Slab.AlongTime.residual,exp_sub,exp_nat_mul,exp_log g.top]
  exact (normalize_sum g p).tsum_eq

lemma budget_le (r : ℕ) (v : 0 < M) (t : ℕ) : budget r M t ≤ 1 :=
  (bill _ _ _).trans (pow_le_one₀ (by positivity) (pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr v.le))))

theorem Ready.error_le (h : Ready β k r n M)
    (a : x ∈ Set.Icc n (2*size r*(2^i*n))) (b : y ∈ Set.Icc n (2*size r*(2^i*n))) :
    error β k (2^i*n) x y ≤ log (r+1:ℝ) := by
  have p := h.floor.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^i))
  have e := (iterate h i x a y b).trans (budget_le r h.rate _)
  have d := mass_le (valid (bare_valid k x y h.nn) p) (Nat.succ_pos r) e
  rw [identify h.nn k p,Nat.cast_succ] at d
  exact (le_log_iff_exp_le (by positivity)).mpr d

theorem Ready.cost_le (h : Ready β k r n M)
    (a : x ∈ Set.Icc n (2*size r*(2^i*n))) (b : y ∈ Set.Icc n (2*size r*(2^i*n))) :
    Lattice.cost β k (2^i*n) x y ≤ 2*log (r+1:ℝ) :=
  (Lattice.cost_bounds h.nn (h.floor.trans
    (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^i))) k x y).2.trans
      (mul_le_mul_of_nonneg_left (h.error_le a b) (by norm_num))

theorem Ready.tail (h : Ready β k r n M)
    (a : x ∈ Set.Icc n (2*size r*(2^i*n))) (b : y ∈ Set.Icc n (2*size r*(2^i*n))) :
    (∑' j, weights (bareList k β x y) (2^i*n) (j+r))^r ≤
      r.factorial * (exp (-M)^(2^i*n))^r := by
  have p := h.floor.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^i))
  exact (tail_factorial (valid (bare_valid k x y h.nn) p) r).trans
    (mul_le_mul_of_nonneg_left ((iterate h i x a y b).trans (bill _ _ _)) (by positivity))

#print axioms identify
#print axioms budget_le
#print axioms Ready.error_le
#print axioms Ready.cost_le
#print axioms Ready.tail

end YMCS.Five.Exterior.Counts
