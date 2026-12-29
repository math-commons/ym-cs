import LoopTimeMoment
import LocalReflect
/-!
# Site Gram matrices and contraction by an insertion on the reflection plane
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

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {ι : Type} [Fintype ι]
variable (a : EvenBox N) (b : 1 ≤ β) {n : ℕ} (e : (N 2).val = endIndex n + 1)
variable (W : ι → Tape ℤ) (q : ∀ i, Front N (W i))

include a b q in
lemma panel_positive {u : Field N → ℝ} (g : Continuous u) (r : Boundary (origin e) u)
    (s : ∀ U, 0 ≤ u U) :
    LinkRP.formPositive (fun i j =>
      expectation β l (fun U => u U * (read C (reverse (W j)) U * read C (W i) U))) := by
  intro z
  let H := fun i j (U : Field N) => z i * conj (z j) *
    (u U * (read C (reverse (W j)) U * read C (W i) U))
  have c (i j) : Continuous (H i j) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp g).mul
      ((read_cont C _).mul (read_cont C _)))
  have p (i j) : z i * conj (z j) *
      expectation β l (fun U => u U * (read C (reverse (W j)) U * read C (W i) U)) =
      expectation β l (H i j) :=
    (Half.factor_out _ _ _ _).symm
  have k (i) := LinkRP.sum_mean β l (H i) (c i)
  simp only [p,k]
  rw [LinkRP.sum_mean β l _ (fun i => continuous_finsetSum _ (fun j _ => c i j))]
  let f := fun U => ∑ i, z i * read C (W i) U
  have d : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (read_cont C _)
  have h : NearSide (origin e) f := by
    intro B U V
    exact sum_congr rfl fun i _ => congrArg (z i * ·) (read_near C e (q i) B U V)
  refine (reflection _ a b l d h g r s).trans_eq ?_
  apply congrArg (expectation β l)
  funext U
  unfold f
  rw [mul_comm (conj _),sum_mul]
  simp only [map_sum,map_mul,read_reverse,read_real,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold H
  ring

include a b q in
theorem site_form :
    LinkRP.formPositive (fun i j => pair β l C (W j) (W i)) := by
  obtain ⟨n,e⟩ := a 2
  simpa only [Complex.ofReal_one,one_mul,pair_eq] using
    panel_positive l C a b e W q (u:=fun _ => 1) continuous_const
      (fun _ _ _ => rfl) (fun _ => zero_le_one)

lemma minus_mean (β : ℝ) (k : ℤ) {f g : Field N → ℂ} (x : Continuous f) (y : Continuous g) :
    expectation β k f - expectation β k g = expectation β k (fun U => f U - g U) := by
  have i : Integrable (fun U => density β k U * f U) (prior N) :=
    ((density_continuous _ _).mul x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable (fun U => density β k U * g U) (prior N) :=
    ((density_continuous _ _).mul y).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [expectation,mul_sub,integral_sub i j,sub_div]

def put {D : Type} [Zero D] (p : ℕ) (w : Tape D) : Tape D := (0,p)::w

lemma pair_defect (β : ℝ) (p : ℕ) (x y : Tape ℤ) :
    pair β l C x y - pair β l C (put p x) (put p y) =
      expectation β l (fun U => defect (C p) U * (read C (reverse x) U * read C y U)) := by
  unfold pair moment
  rw [minus_mean β l (read_cont C _) (read_cont C _)]
  apply congrArg (expectation β l)
  funext U
  rw [read_append,read_append]
  simp only [put,reverse,retime_cons,read_cons,neg_zero,Int.cast_zero,defect,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj',insertion_real]
  ring

include a b q in
theorem put_form (p : ℕ) :
    LinkRP.formPositive (fun i j =>
      pair β l C (W j) (W i) - pair β l C (put p (W j)) (put p (W i))) := by
  obtain ⟨n,e⟩ := a 2
  simp_rw [pair_defect]
  exact panel_positive l C a b e W q (defect_cont _) (defect_boundary e _) (defect_nonnegative _)

#print axioms panel_positive
#print axioms site_form
#print axioms minus_mean
#print axioms pair_defect
#print axioms put_form

end YMCS.Torus.WilsonLoop.Time
