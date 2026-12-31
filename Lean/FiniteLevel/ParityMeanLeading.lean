import ParityMeanGrade
/-!
# Leading normalized mean without a stationarity hypothesis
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
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

def meanTwo (i : Fin n) (X : ι → Colour.Triple) :=
  Y V P tag v s i 2 X + U V P tag v s 1 X * Y V P tag v s i 1 X

include row hv

lemma order_first (i : Fin n) (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) 2
      (weight V P tag s X * mark V P tag s i X) = meanTwo V P tag v s i X := by
  obtain ⟨a,b,c⟩ := order_weight V P tag v s row hv X
  dsimp only at a b c
  rw [mul2 _ _ (order_sum V),a,b,mark,order_empty V P tag v s row hv,
    one_mul,mul_zero,add_zero,order_part V P tag v s row hv,
    order_part V P tag v s row hv]
  rfl

lemma order_vacuum :
    sample (highOrder V) (character v hv) 0 (Z V P tag s) = 1 := by
  letI := gaussian_prob ι P
  rw [Z,← ContinuousLinearMap.integral_comp_comm _ (weight_int V P tag s row)]
  have h (X) : sample (highOrder V) (character v hv) 0 (weight V P tag s X) = 1 :=
    (order_weight V P tag v s row hv X).1
  simp [h]

include hit

lemma order_mean (i : Fin n) (d : ℕ) :
    sample (highOrder V) (character v hv) d (single V P tag s j i) =
      shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i v) d := by
  rw [single,pack_sample _ (single_abs V P tag s row j hit i)]
  apply tsum_congr
  intro m
  rw [single_coeff]

lemma order_small (i : Fin n) (d : ℕ) (e : d < 2 ∨ Odd d) :
    sample (highOrder V) (character v hv) d (single V P tag s j i) = 0 := by
  rw [order_mean V P tag v s row hv j hit]
  apply tsum_zero_of
  intro m
  split
  next b =>
    by_contra live
    obtain ⟨y,z⟩ := inherited_order V P j tag v s row i m live
    rw [b] at y z
    exact e.elim (not_lt.mpr y) (Nat.not_odd_iff_even.mpr z)
  rfl

theorem order_two (i : Fin n) :
    sample (highOrder V) (character v hv) 2 (single V P tag s j i) =
      ∫ X, meanTwo V P tag v s i X ∂gaussian ι P := by
  have h := congrArg (sample (highOrder V) (character v hv) 2) (first_eq V P tag s row j hit i)
  have m := order_small V P tag v s row hv j hit i
  rw [mul2 _ _ (order_sum V),order_vacuum V P tag v s row hv,
    m 1 (.inl (by decide)),m 0 (.inl (by decide)),one_mul,mul_zero,mul_zero,add_zero,add_zero,
    first,← ContinuousLinearMap.integral_comp_comm _ (first_int V P tag s row i)] at h
  simp_rw [order_first V P tag v s row hv] at h
  exact h.symm

#print axioms order_mean
#print axioms order_two
end YMCS.Curvature.Jet.Response
end
