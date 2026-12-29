import IsotropicMesh
/-!
# The sampled spectrum and moment identities on the actual signed Wilson meshes
The one-step spectrum is the sorted list from TorusStressBare. The mesh side
counts start at two, which is essential for its exact moment theorem.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Stress

namespace Schedule
variable (B : Schedule) (l j : ℕ) {t x y m : ℕ}

def panelLog (x y : ℕ) :=
  fun n => leafLog (beta 1 (B.spacing j)) l n (B.side j x).val (B.side j y).val

def eig (x y : ℕ) :=
  bareList l (beta 1 (B.spacing j)) (B.side j x).val (B.side j y).val

theorem genuine (x y : ℕ) :
    TwoStep (B.panelLog l j x y) (B.eig l j x y) := by
  have a := B.spacing_pos j
  exact bare_valid _ _ _ (by unfold beta; positivity)

lemma ntime (p : 0 < t) : 2 ≤ t * B.count j :=
  (B.count_two j).trans (Nat.le_mul_of_pos_left _ p)

theorem log_eq (p : 0 < t) (x y : ℕ) :
    B.logs l j (t,x,y) = B.panelLog l j x y (t * B.count j) := by
  have h (n : ℕ) : Bridge.Chart.length (B.side j n).val = B.side j n := by
    apply Subtype.ext
    exact max_eq_right (show 1 ≤ (B.side j n).val from (B.side j n).pos)
  have a : (B.mesh j (t,x,y)).sides =
      Bridge.Chart.dim (t * B.count j) (B.side j x).val (B.side j y).val := by
    rw [← B.side_exact j p]
    unfold Bridge.Chart.dim
    rw [h,h,h]
    rfl
  unfold logs physicalLog panelLog leafLog
  rw [a]
  rfl

def weights (t x y : ℕ) (i : ℕ) :=
  unitWeight (B.eig l j x y) i ^ (t * B.count j)
def tailAt (r : ℕ) : Rate := fun t x y => ∑' i, B.weights l j t x y (i+r)

lemma weights_sum (p : 0 < t) (x y : ℕ) :
    HasSum (B.weights l j t x y)
      (exp (B.logs l j (t,x,y)) / B.eig l j x y 0 ^ (t*B.count j)) := by
  rw [B.log_eq l j p]
  exact normalize_sum (B.genuine l j x y) (B.ntime j p)

theorem unit (p : 0 < t) (x y : ℕ) : UnitList (B.weights l j t x y) := by
  have a := B.genuine l j x y
  have n (i : ℕ) : 0 ≤ unitWeight (B.eig l j x y) i := div_nonneg (a.1 _) a.top.le
  refine ⟨fun i => pow_nonneg (n i) _,?_,?_,(B.weights_sum l j p x y).summable⟩
  · simp only [weights,unitWeight,div_self a.top.ne',one_pow]
  intro i h e
  exact pow_le_pow_left₀ (n h) (div_le_div_of_nonneg_right (a.2.1 e) a.top.le) _

lemma weight_power (m t x y i : ℕ) :
    B.weights l j t x y i ^ m = B.weights l j (m*t) x y i := by
  unfold weights
  rw [← pow_mul,show t * B.count j * m = m*t*B.count j by ring]

theorem probability (p : 0 < t) (q : 0 < m) (x y : ℕ) :
    exp (B.logs l j (m*t,x,y) - m * B.logs l j (t,x,y)) =
    (mass (B.weights l j t x y))⁻¹ ^ m * moments (B.weights l j t x y) m := by
  have a := (B.genuine l j x y).top
  rw [mass,(B.weights_sum l j p x y).tsum_eq,moments]
  simp_rw [weight_power]
  rw [(B.weights_sum l j (Nat.mul_pos q p) x y).tsum_eq,exp_sub,exp_nat_mul,
    inv_div,div_pow,← pow_mul,show t*B.count j*m = m*t*B.count j by ring]
  have n := pow_pos a (m*t*B.count j)
  field_simp

theorem readout (r : ℕ) (p : 0 < t) {u : ℝ}
    (h : B.tailAt l j r t (2*t) (2*t) ≤ u) :
    Readout l r (B.square j t) u := by
  refine ⟨_,B.unit l j p (2*t) (2*t),?_,h⟩
  intro m q _
  rw [B.copied_log l j p q]
  exact B.probability l j p q _ _

end Schedule

#print axioms Schedule.genuine
#print axioms Schedule.log_eq
#print axioms Schedule.weights_sum
#print axioms Schedule.unit
#print axioms Schedule.weight_power
#print axioms Schedule.probability
#print axioms Schedule.readout

end FiveBox
end YMCS.Marked.FiniteLevel
