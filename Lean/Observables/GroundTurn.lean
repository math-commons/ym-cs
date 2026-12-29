import GroundTest

/-!
# The finite spatial pressure inequality with the determinant phase intact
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

lemma unmarked_cycle (N : Shape) (β : ℝ) (k : ℤ) :
    Torus.Z (N ∘ cyc) β k = Torus.Z N β k := by
  have m := axis_law (N:=N) cyc
  unfold Torus.Z
  rw [← m.map_eq,integral_map m.measurable.aemeasurable]
  · simp only [density_cycle]
  rw [m.map_eq]
  exact (density_continuous β k).aestronglyMeasurable

lemma log_cycle (β : ℝ) (k : ℤ) (n m j : ℕ) :
    leafLog β k n m j = leafLog β k m j n := by
  have w := unmarked_cycle (Torus.Bridge.Chart.dim n m j) β k
  rw [Shell.Unpaired.cycle_dimension] at w
  rw [leafLog,leafLog,w]

lemma first_power (h : Stress.TwoStep D X) (v : 2 ≤ n) (i : ℕ) :
    X i ^ n ≤ exp (D n) := by
  have q := h.2.2 n v
  have s := q.summable.sum_le_tsum {i} (fun j _ => pow_nonneg (h.1 j) _)
  rwa [sum_singleton,q.tsum_eq] at s

lemma time_triple (h : Stress.TwoStep D X) (v : 2 ≤ n) :
    D (3*n) ≤ 3*D n := by
  have a := h.2.2 (3*n) (by omega)
  have b := (h.2.2 n v).mul_left (exp (D n)^2)
  apply exp_le_exp.mp
  rw [show exp (3*D n) = exp (D n)^2 * exp (D n) by rw [show 3*D n = D n+D n+D n by ring,
    exp_add,exp_add,sq]]
  refine hasSum_le (fun i => ?_) a b
  rw [Nat.mul_comm,pow_mul,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (h.1 i) _) (first_power h v i) _)
    (pow_nonneg (h.1 i) _)

theorem triple_space (b : 0 ≤ β) (k : ℤ) (n : ℕ) (v : 2 ≤ m) (w : 2 ≤ j) :
    leafLog β k n (3*m) (3*j) ≤ 9 * leafLog β k n m j := by
  rw [log_cycle,log_cycle β k n m j]
  have h := time_triple (bare_valid k (3*j) n b) v
  change leafLog β k (3*m) (3*j) n ≤ 3*leafLog β k m (3*j) n at h
  rw [log_cycle β k m (3*j) n] at h
  have t := time_triple (bare_valid k n m b) w
  rw [log_cycle β k m j n]
  linarith only [h,t]

#print axioms unmarked_cycle
#print axioms log_cycle
#print axioms first_power
#print axioms time_triple
#print axioms triple_space

end YMCS.Five.Exterior.Slab.AlongTime
