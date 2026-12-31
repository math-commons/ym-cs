import ParityMeanLeading
import JetShadeGaussian
/-!
# The connected background expansion starts at order two and is even
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)

include row in
lemma marked_order (m : α →₀ ℕ) (live : selection V P j tag v s volume m ≠ 0) :
    2 ≤ highOrder V m ∧ Even (highOrder V m) := by
  unfold selection two at live
  split at live
  next n =>
    have hh : jet V P s volume (active j {0,1}) (j 0) m ≠ 0 := right_ne_zero_of_mul live
    have e := Nat.not_odd_iff_even.mp (fun h =>
      hh (odd_zero V P s volume Slice.triple_dim row (mark_mem j) m h))
    have k : LinearTag.count tag m = 2 := by rw [tally_count,n.1,n.2]
    refine ⟨?_,e⟩
    rw [← k]
    unfold LinearTag.count highOrder Finsupp.sum
    apply sum_le_sum
    intro a _
    split
    · omega
    exact Nat.le_mul_of_pos_left _ (V.pos a)
  contradiction

include row hv hit
lemma pair_shell (d : ℕ) :
    sample (highOrder V) (character v hv) d (pair V P s j tag) =
      shell (highOrder V) (selection V P j tag v s volume) d := by
  rw [pair,pack_sample _ (pair_abs V P s row j tag hit)]
  apply tsum_congr
  intro m
  rw [pair_coeff]

lemma pair_small (d : ℕ) (e : d < 2 ∨ Odd d) :
    sample (highOrder V) (character v hv) d (pair V P s j tag) = 0 := by
  rw [pair_shell V P tag v s row hv j hit]
  apply tsum_zero_of
  intro m
  split
  next b =>
    by_contra live
    obtain ⟨y,z⟩ := marked_order V P tag v s row j m live
    rw [b] at y z
    exact e.elim (not_lt.mpr y) (Nat.not_odd_iff_even.mpr z)
  rfl

#print axioms marked_order
#print axioms pair_shell
#print axioms pair_small
end YMCS.Curvature.Jet.Response
end
