import WilsonKernel
/-!
# The exact sampled kernel is dominated all the way to both contacts
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


def staircase (S : ℕ) (v : ℤ → ℝ) (t : ℝ) := v ⌊t * S⌋

lemma measurable_staircase (S : ℕ) (v : ℤ → ℝ) : Measurable (staircase S v) :=
    (measurable_of_countable v).comp (measurable_id.mul_const (S:ℝ)).floor

lemma floor_fits (h : 0 < S) {t : ℝ} (b : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ ⌊t*S⌋ ∧ ⌊t*S⌋ < (S:ℤ) := by
  have a := b.1
  refine ⟨Int.floor_nonneg.mpr (by positivity),Int.floor_lt.mpr ?_⟩
  rw [Int.cast_natCast]
  exact mul_lt_of_lt_one_left (by positivity) b.2

theorem Cool.dominate (q : Cool S θ v) {t : ℝ} (b : t ∈ Set.Ioo (0:ℝ) 1) :
    |staircase S v t| ≤ envelope θ t := by
  obtain ⟨z,r⟩ := floor_fits q.period b
  have p := b.1
  have k := sub_pos.mpr b.2
  rw [staircase,abs_of_nonneg (zero_le_one.trans (q.floor _ z r)),envelope,mul_add]
  by_cases a : 2*⌊t*S⌋ ≤ (S:ℤ)
  · exact (q.edge p _ z a (by linarith only [Int.lt_floor_add_one (t*S)])).trans
      (le_add_of_nonneg_right (by positivity))
  rw [← q.turn ⌊t*S⌋]
  refine (q.edge k _ (by omega) (by omega) ?_).trans (le_add_of_nonneg_left (by positivity))
  rw [Int.cast_sub,Int.cast_natCast]
  linarith only [Int.floor_le (t*S)]

#print axioms staircase
#print axioms measurable_staircase
#print axioms floor_fits
#print axioms Cool.dominate
end YMCS.Torus.WilsonLoop.Profile
