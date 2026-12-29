import LoopStepBarrier
/-!
# The energy of a sum of equally spaced arcs is a sum of increments
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Band
def energy (f : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, (f (i+j) - f (i+j+1))

lemma telescope (f : ℕ → ℝ) (r m : ℕ) :
    ∑ j ∈ range m, (f (r+j) - f (r+j+1)) = f r - f (r+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,show r+(m+1)=r+m+1 by omega]
    ring

lemma difference (d : ℕ → ℝ) (m : ℕ) :
    energy (fun i => 1-d i) m = ∑ i ∈ range m, (d (i+m) - d i) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [telescope (fun i => 1-d i)]
  ring

def lag (d : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, (d m - d i)

lemma split_lag (d : ℕ → ℝ) (m : ℕ) :
    lag d (2*m) = lag d m + m*(d (2*m)-d m) +
      ∑ i ∈ range m, (d (2*m) - d (m+i)) := by
  unfold lag
  rw [two_mul, Finset.sum_range_add]
  congr 1
  rw [show (m:ℝ)*(d (m+m)-d m)=∑ _i ∈ range m, (d (m+m)-d m) by simp [mul_sub],← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Band

end Step

#print axioms Step.Band.telescope
#print axioms Step.Band.difference
#print axioms Step.Band.split_lag

end YMCS.Torus.WilsonLoop.Time
