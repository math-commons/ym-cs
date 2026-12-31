import JetEquations
/-!
# Measuring powers above the first available marked degree

Deduct two at every marked occurrence. Under the no-linear-letter
rule this gives an additive grading even on the countable alphabet.
The degree-two sample in this grading reads the inherited fourth
or direct sixth shell respectively.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

variable (e : Fin 2 ↪ ι) (t : α → Option (Fin 2)) (sup : Support V e t)

def Quiet : Prop := ∀ a, tag a ≠ none → V.p a = 1 → v a = 0 ∨ V.coeff a = 0

def grade (m : α →₀ ℕ) := m.sum fun a k => (V.p a - (if tag a = none then 0 else 2)) * k

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma grade_add (i k : α →₀ ℕ) : grade V tag (i+k) = grade V tag i + grade V tag k :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ => Nat.mul_add _)

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma grade_single (a : α) :
    grade V tag (Finsupp.single a 1) = V.p a - (if tag a = none then 0 else 2) := by
  rw [grade,Finsupp.sum_single_index (by simp),mul_one]

include row

theorem mean_grade (q : Quiet V tag v) (i : Fin n) (m : α →₀ ℕ)
    (h : LocalTag.series V (twice P s) j tag volume i v m ≠ 0) :
    highOrder V m = 2 + grade V tag m := by
  have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
  unfold LocalTag.series LinearTag.one LinearTag.value at h
  split at h
  next u =>
    rw [← WilsonLoop.Marked.High.jet_eq V P s volume Slice.triple_dim row hx] at h
    have ord (a) (ha : a ∈ m.support) (p : tag a ≠ none) : 2 ≤ V.p a := by
      have hp := V.pos a
      by_contra! bad
      rcases q a p (by omega) with z|z
      · apply (left_ne_zero_of_mul h : power v m ≠ 0)
        unfold power Finsupp.prod
        exact prod_eq_zero ha (by simp only [z,zero_pow (Finsupp.mem_support_iff.mp ha)])
      exact (right_ne_zero_of_mul h) (erase_zero V P s volume Slice.triple_dim row hx ha z)
    have k : highOrder V m = 2 * LinearTag.count tag m + grade V tag m := by
      unfold LinearTag.count highOrder grade Finsupp.sum
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      by_cases d : tag a = none
      · simp [d]
      simp only [if_neg d]
      rw [← add_mul,Nat.add_sub_of_le (ord a ha d)]
    rwa [u,mul_one] at k
  contradiction

include hv hit in
theorem mean_sample (q : Quiet V tag v) (i : Fin n) (r : ℕ) :
    sample (grade V tag) (character v hv) r (single V P tag s j i) =
      shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i v) (2+r) := by
  rw [single,pack_sample _ (single_abs V P tag s row j hit i)]
  apply tsum_congr
  intro m
  rw [single_coeff]
  by_cases d : LocalTag.series V (twice P s) j tag volume i v m = 0
  · simp [d]
  rw [mean_grade V P tag v s row j q i m d]
  simp

include hv sup in
theorem pair_sample (q : Quiet V t v) (r : ℕ) :
    sample (grade V t) (character v hv) r (pair V P s e t) =
      shell (highOrder V) (selection V P e t v s volume) (4+r) := by
  rw [pair,pack_sample _ (pair_abs V P s row e t sup)]
  apply tsum_congr
  intro m
  rw [pair_coeff]
  by_cases d : selection V P e t v s volume m = 0
  · simp [d]
  have k : highOrder V m = 4 + grade V t m :=
    (selected_order V P e t v s volume Slice.triple_dim row q m d).1
  rw [k]
  simp

include hv hit in
lemma mean_odd (q : Quiet V tag v) (i : Fin n) :
    sample (grade V tag) (character v hv) 1 (single V P tag s j i) = 0 := by
  rw [mean_sample V P tag v s row hv j hit q]
  apply tsum_zero_of
  intro m
  split
  next b =>
    by_contra live
    obtain ⟨y,d⟩ := (inherited_order V P j tag v s row i m live).2
    omega
  rfl

include hv sup in
lemma pair_odd (q : Quiet V t v) :
    sample (grade V t) (character v hv) 1 (pair V P s e t) = 0 := by
  rw [pair_sample V P v s row hv e t sup q]
  apply tsum_zero_of
  intro m
  split
  next b =>
    by_contra live
    obtain ⟨y,d⟩ := (selected_order V P e t v s volume Slice.triple_dim row q m live).2
    omega
  rfl

#print axioms mean_sample
#print axioms pair_sample
end YMCS.Curvature.Jet.Response
end
