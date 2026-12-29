import RealGram
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    {p : E}


omit [Fintype n] in
lemma real_product {s : Finset n} {f : n → E → ℝ}
    (h : ∀ i, ContDiffAt ℝ ω (f i) p) :
    ContDiffAt ℝ ω (fun x => ∏ i ∈ s, f i x) p := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

lemma analytic_det {T : E → Matrix n n ℝ}
    (h : ∀ i j, ContDiffAt ℝ ω (fun x => T x i j) p) :
    ContDiffAt ℝ ω (fun x => (T x).det) p := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact real_product fun i => h (σ i) i

theorem gram_analytic {f : E → A →ₗ[ℝ] B}
    (h : ∀ v, ContDiffAt ℝ ω (fun x => f x v) p) :
    ContDiffAt ℝ ω (fun x => gramTest (f x)) p := by
  let b := Module.finBasis ℝ B
  let a := Module.finBasis ℝ A
  have atc (i j) : ContDiffAt ℝ ω (fun x => coordinates (f x) i j) p := by
    simp only [coordinates,LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p (h (a j))
  apply analytic_det
  intro i j
  simp only [mul_apply,transpose_apply]
  exact ContDiffAt.sum fun k _ => (atc k i).mul (atc k j)

end
end YMCS.Torus.Vacuum.Slice.Continuation
