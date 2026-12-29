import ReachThree
/-!
# Separate the target distance from the available sampling interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Arc
def spacing (R S D : ℝ) := span S / count R D
def fare (R S D : ℝ) := D + ((count R D:ℝ)+1)*log (2/spacing R S D)

lemma nested (a : 4 ≤ R) (i : R ≤ S) : span S ≤ span R := by
  have p : 0 < R := by linarith
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma step_bounds (a : 4 ≤ R) (i : R ≤ S) (b : 0 ≤ D) :
    0 < spacing R S D ∧ spacing R S D ≤ span S := by
  have p := span_pos (a.trans i)
  have c := count_one a b
  have t := zero_lt_one.trans_le c
  exact ⟨div_pos p t,div_le_self p.le c⟩

lemma fare_nn (a : 4 ≤ R) (i : R ≤ S) (b : 0 ≤ D) : 0 ≤ fare R S D := by
  obtain ⟨p,q⟩ := step_bounds a i b
  have h := log_nonneg ((le_div_iff₀ p).mpr (by linarith [span_small (a.trans i)] : 1*spacing R S D ≤ 2))
  unfold fare
  positivity

theorem paid_step (a : 4 ≤ R) (i : R ≤ S) (b : 0 ≤ D) :
    exp (-fare R S D)*(2/spacing R S D)^(count R D) = exp (-D)*spacing R S D/2 := by
  have v := (step_bounds a i b).1
  have t : 0 < 2/spacing R S D := by positivity
  conv_lhs =>
    rhs
    arg 1
    rw [← exp_log t]
  rw [← exp_nat_mul,← exp_add,show -fare R S D + (count R D:ℝ)*log (2/spacing R S D)
    = -D-log (2/spacing R S D) by unfold fare; ring,exp_sub,exp_log t]
  field_simp

#print axioms nested
#print axioms step_bounds
#print axioms fare_nn
#print axioms paid_step
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
