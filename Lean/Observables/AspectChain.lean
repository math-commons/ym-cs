import AspectZero

/-!
# Replace the comparison cube by the next box in a single sequence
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

def periodAt (R : ℝ) (i : ℕ) := ratio i * length R i
def pressure (P : Period → ℝ) (R : ℝ) (i : ℕ) :=
  dens (Stress.rect P) (periodAt R i) (length R i) (length R i)
def consecutive (P : Period → ℝ) (R : ℝ) := Summable (drop R (pressure P R))

lemma period_pos (p : 0 < R) (n : ℕ) : 0 < periodAt R n := mul_pos (ratio_pos n) (long p n)

lemma period_next (R : ℝ) (n : ℕ) : periodAt R (n+1) = 6 * periodAt R n := by
  rw [periodAt,twice,later,periodAt]
  ring

lemma pressure_anti (h : Trace (Stress.rect P)) (u : 0 < R) : Antitone (pressure P R) := by
  apply antitone_nat_of_succ_le
  intro i
  have t := longer u (Nat.le_succ i)
  exact dens_anti h (period_pos u i) (long u i) (long u i)
    (by rw [period_next]; linarith only [period_pos u i] : periodAt R i ≤ periodAt R (i+1)) t t

lemma chain_lower (h : Trace (Stress.rect P)) (u : 0 < R)
    (t : Tendsto (pressure P R) atTop (𝓝 z)) (b : 0 < L) :
    z ≤ dens (Stress.rect P) L L L := by
  refine le_of_tendsto t ?_
  filter_upwards [(grows u).eventually (eventually_ge_atTop L)] with i j
  exact dens_anti h b b b (j.trans (le_mul_of_one_le_left (long u i).le
    (by linarith only [tall i] : 1 ≤ ratio i))) j j

theorem consecutive.prices (v : consecutive P R) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < R) : series P R := by
  have h := Band.raw_trace p a
  obtain ⟨z,t,w⟩ := recover u (pressure_anti h u) v
  refine Summable.of_nonneg_of_le (bill_nn p a u) (fun i => ?_) w
  rw [bill,price_identity P (long u i) (ratio_pos i)]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (chain_lower h u t (period_pos u i)) _)
    (pow_nonneg (long u i).le _)

#print axioms period_pos
#print axioms period_next
#print axioms pressure_anti
#print axioms chain_lower
#print axioms consecutive.prices

end YMCS.Five.Exterior.Slab.AlongTime
