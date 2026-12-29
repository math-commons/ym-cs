import LoopTimeTrialPair
/-!
# A scalar Poincaré criterion using single unit-slab differences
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer CommonTime

/-- Increase the absolute delay of a rational test by an integer number of time units. -/
def delay (n : ℕ) : TestWord → TestWord
  | [] => []
  | ((a,b),i)::v => ((n*(b+1)+a,b),i)::v

lemma delayed_witness (n : ℕ) (v : TestWord) : witness (delay n v) = later n (witness v) := by
  cases v with
  | nil => rfl
  | cons z v =>
    obtain ⟨⟨a,b⟩,i⟩ := z
    rw [delay,witness,witness,decode,decode,record,record,← later_add]
    congr 2
    rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (by positivity)]

namespace Euclidean
variable (a : Euclidean S)
include a

lemma scan_delay (n : ℕ) (v : TestWord) (t : ℝ≥0) :
    scan S (delay n v) t = scan S v ((n:ℝ≥0)+n+t) := by
  rw [scan,scan,delayed_witness,← later_add,a.balanced]
  ring_nf

lemma bend_delay (n : ℕ) (v : TestWord) (t : ℝ≥0) :
    scanBend S (delay n v) t = scanBend S v ((n:ℝ≥0)+n+t) := by
  simp only [scanBend,lowerByOne,a.scan_delay,add_assoc]

lemma size_delay (n : ℕ) (v : TestWord) :
    trialSize S (delay n v) 0 = trialSize S v n := by
  simp only [trialSize,Nat.cast_zero,zero_add,a.bend_delay,add_assoc]

lemma energy_delay (n : ℕ) (v : TestWord) :
    trialEnergy S (delay n v) 0 = trialEnergy S v n := by
  simp only [trialEnergy,Nat.cast_zero,zero_add,lowerByOne,a.bend_delay,add_assoc]

end Euclidean

def deficit (μ : ℝ) (S : Data) (v : TestWord) := μ * trialSize S v 0 - trialEnergy S v 0

namespace Model
variable [CompleteSpace E] (A : Model S E)

theorem slab_active : Active (reduced A.flow) ↔ ∃ v, 0 < trialSize S v 0 := by
  rw [A.active_iff_trial]
  apply exists_congr
  intro v
  rw [A.trial_size,Nat.cast_zero,(reduced A.flow).start,sq_pos_iff,norm_ne_zero_iff]

theorem slab_gap (μ : ℝ) : Gap (reduced A.flow) μ ↔ ∀ v, deficit μ S v ≤ 0 := by
  constructor
  · intro g v
    rw [deficit,A.trial_size,A.trial_energy,Nat.cast_zero,(reduced A.flow).start,
      (reduced A.flow).start,sub_nonpos]
    exact (gap_iff_coercive _ _).mp g _ _ (trial_graph _ _) (delta_excited _ _)
  intro k
  refine (A.gap_iff_late μ).mpr fun v => (Eventually.of_forall fun n => ?_).frequently
  have b := k (delay n v)
  rw [deficit,A.law.size_delay,A.law.energy_delay,A.trial_size,A.trial_energy,sub_nonpos] at b
  exact b
end Model

theorem Grid.Readings.deficit_limit {I : Type} {f : Filter I} [f.IsCountablyGenerated]
    (R : Grid.Readings f S) (μ : ℝ) (v : TestWord) :
    Tendsto (fun j => deficit μ (R.readAt j) v) f (𝓝 (deficit μ S v)) :=
  ((R.trial_size v 0).const_mul μ).sub (R.trial_energy v 0)

#print axioms delayed_witness
#print axioms Euclidean.scan_delay
#print axioms Euclidean.bend_delay
#print axioms Euclidean.size_delay
#print axioms Euclidean.energy_delay
#print axioms Model.slab_active
#print axioms Model.slab_gap
#print axioms Grid.Readings.deficit_limit

end YMCS.Torus.WilsonLoop.Time
