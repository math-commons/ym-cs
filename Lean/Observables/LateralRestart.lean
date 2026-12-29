import LateralRank

/-!
# Restart at the integer that survives in the thermodynamic limit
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
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

lemma heat_moment (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (x y : ℕ) (v : 0 < m) :
    exp (Lattice.error β k (m*t) x y) = moments (weights (bareList k β x y) t) m := by
  rw [← identify p k (a.trans (Nat.le_mul_of_pos_left _ v)),mass,moments]
  exact tsum_congr fun i => by simp only [weights,← pow_mul,Nat.mul_comm t m]

lemma new_budget (p : 2 ≤ t) (d : ℕ) : budget d (1/t) t = budget d 1 1 := by
  have q := two_pos_nat p
  unfold budget
  push_cast
  field_simp

theorem Flat.restart (b : Flat β k d) (v : 0 ≤ β) (p : 0 < d) :
    ∀ᶠ t in atTop, Ready β k d t (1/t) := by
  let ε := min (1/2) (budget d 1 1 / (2*factor d))
  have f := factor_pos d
  have c := budget_pos d 1 1
  have z : 0 < ε := lt_min (by norm_num) (by positivity)
  have y : factor d*ε < budget d 1 1 := by
    have w := (le_div_iff₀ (by positivity : 0 < 2*factor d)).mp
      (show ε ≤ budget d 1 1/(2*factor d) from min_le_right ..)
    linarith only [w,c]
  have m := y.trans_le (budget_le d one_pos 1)
  filter_upwards [eventually_ge_atTop 2,b (2*size d)
    (Nat.mul_pos (by decide) (size_pos _)) ε z] with t a w
  have u := two_pos_nat a
  refine ⟨v,p,by positivity,a,?_⟩
  intro x i y₀ j
  rw [new_budget a]
  refine le_trans ?_ y.le
  apply close_integer p le_rfl z.le (min_le_left ..) m
    (fun i => exp (Lattice.error β k (i*t) x y₀)) ?_ (valid (bare_valid k x y₀ v) a) one_pos
  · intro i h
    rw [one_pow,one_mul,heat_moment v a k x y₀ h]
  exact fun i₀ h u => (w _ (multiple t h u) _ i _ j).le

theorem Ready.survives (h : Ready β k r n M) :
    ∃ (d : ℕ) (A : ℝ), 0 < d ∧ d ≤ r ∧ exp A = d ∧ Settles β k r M A ∧
      Flat β k d ∧ ∀ᶠ t in atTop, Ready β k d t (1/t) := by
  obtain ⟨A,w⟩ := h.settles
  obtain ⟨d,p,b,z⟩ := h.integer w
  have u := h.flat w
  rw [z] at u
  exact ⟨d,A,p,b,z,w,u,u.restart h.nn p⟩

#print axioms heat_moment
#print axioms new_budget
#print axioms Flat.restart
#print axioms Ready.survives

end YMCS.Five.Exterior.Counts
