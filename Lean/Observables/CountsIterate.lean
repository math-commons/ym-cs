import CountsGrow

/-!
# Dyadic bootstrap on the regulator at fixed spacing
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

def budget (r : ℕ) (M : ℝ) (t : ℕ) := exp (-(r:ℝ)*M*t) / fee r ^ 4

lemma budget_pos (r : ℕ) (M : ℝ) (t : ℕ) : 0 < budget r M t :=
  div_pos (exp_pos _) (pow_pos (fee_pos r) _)

lemma budget_small (hr : 0 < r) (hm : 0 < M) (ht : 2 ≤ t) :
    fee r * (fee r * budget r M t) < 1 := by
  have q := fee_pos r
  have e : exp (-(r:ℝ)*M*t) < 1 := exp_lt_one_iff.mpr (by
    have v : (0:ℝ) < r := by exact_mod_cast hr
    have w : 0 < t := by omega
    rw [neg_mul,neg_mul]
    exact neg_lt_zero.mpr (by positivity))
  have d := e.trans_le (one_le_pow₀ (fee_one r) (n := 2))
  unfold budget
  field_simp
  simpa only [neg_mul] using d

lemma budget_double (r : ℕ) (M : ℝ) (t : ℕ) :
    budget r M (2*t) = (fee r * (fee r * budget r M t))^2 := by
  have q := fee_pos r
  unfold budget
  rw [Nat.cast_mul,Nat.cast_ofNat,
    show -(r:ℝ)*M*(2*t) = -(r:ℝ)*M*t + -(r:ℝ)*M*t by ring,exp_add]
  field_simp

structure Ready (β : ℝ) (k : ℤ) (r n : ℕ) (M : ℝ) : Prop where
  nn : 0 ≤ β
  rank : 0 < r
  rate : 0 < M
  floor : 2 ≤ n
  seed : Covers β k r n n (budget r M n)

theorem iterate (i : Ready β k r n M) (j : ℕ) :
    Covers β k r n (2^j*n) (budget r M (2^j*n)) := by
  induction j with
  | zero => simpa using i.seed
  | succ j ih =>
    have g : n ≤ 2^j*n := Nat.le_mul_of_pos_left _ (by positivity)
    have p := i.floor.trans g
    rw [pow_succ',mul_assoc,budget_double]
    intro x hx y hy
    have u := grow i.nn g p (budget_pos _ _ _).le
      (budget_small i.rank i.rate p) ih (x:=x) (y:=y)
    rw [show 2 * size r * (2 * (2 ^ j * n)) = 4 * size r * (2 ^ j * n) by ring] at hx hy
    have v := bare_valid k x y i.nn
    exact (cool v p _).trans (pow_le_pow_left₀ (u_nn (valid v p) _) (u hx hy) _)

#print axioms budget_pos
#print axioms budget_small
#print axioms budget_double
#print axioms iterate

end YMCS.Five.Exterior.Counts
