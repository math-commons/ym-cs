import VacuumDensity

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)


namespace VacuumDensity
open Schur.Window Schur.Window.Density
variable {N : Shape} (D₁ : Schur.Cov N) (e f : Site N × Axis) (k : Axis)
    (u : AngleSlot N → ℝ) (hu : Box u)

open Real
variable {γ J : ℝ} (p : 0 < γ) (w₀ : 0 < J)
def Bound (γ J : ℝ) :=
  ∀ (x y : Site N) (i j : Axis), ‖Schur.Window.kernel D₁ (y-x) i j‖ ≤
    J * exp (-γ * dist (locate y) (locate x))
variable (z : Bound D₁ γ J) (d : r ≤ γ/2)

include p in
lemma count (x : Site N) :
    ∑ f : Site N × Axis, exp (-(γ/2) * dist (locate x) (locate f.1)) ≤
      RootCount.price 3 (γ/2) 0 := by
  let a (f : Site N × Axis) := (f.2,YMCS.Ward.Path.offset x f.1)
  have h : Function.Injective a := by
    intro y z e
    obtain ⟨j,k⟩ := Prod.mk.inj e
    exact Prod.ext (WilsonFree.offset_inj _ k) j
  apply RootCount.shells (by positivity : 0 < γ/2) _ a h
  intro y i
  rw [add_zero,dist_comm]
  exact (actualGrid N).axis _ _ _

lemma far_letter :
    cost (w (fineMark N) hr {locate e.1}) (letters f k) =
      exp (r*dist (locate e.1) (locate f.1)) := by
  rw [letters,letter,atomCost]
  simp [w,fineMark,Finsupp.support_single,Metric.diam_pair]

include z d w₀ in
theorem product_cost :
    cost (w (fineMark N) hr {locate e.1}) (term D₁ e f k) ≤
      J * exp (-(γ/2)*dist (locate e.1) (locate f.1)) := by
  have a := attach (fineMark N) hr (Set.mem_singleton (locate e.1)) (letters f k) (letters e k)
  have b := a.trans (mul_le_of_le_one_right (SpatialCost.nonneg _ _) (fit_letter hr e k))
  rw [far_letter] at b
  have s : |scalar D₁ e f| ≤ J * exp (-γ*dist (locate e.1) (locate f.1)) := by
    unfold scalar
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),dist_comm]
    refine le_trans ?_ (z e.1 f.1 e.2 f.2)
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (Complex.abs_re_le_norm _)
  rw [term,scaleCost]
  refine (mul_le_mul s b (SpatialCost.nonneg _ _) (by positivity)).trans ?_
  rw [mul_assoc,← Real.exp_add,← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)) w₀.le

def price (γ J : ℝ) := 3*(3*(J * RootCount.price 3 (γ/2) 0))

include z d p w₀ in
theorem price_bound :
    pays hr (price γ J) (density D₁) := by
  intro x
  refine (sumCost _ _ _).trans ?_
  have term₁ (k i : Axis) :
      cost (w (fineMark N) hr {locate x}) (∑ f, term D₁ (x,i) f k) ≤
        J * RootCount.price 3 (γ/2) 0 := by
    refine (sumCost _ _ _).trans ((sum_le_sum (fun f _ =>
      product_cost hr D₁ (x,i) f k w₀ z d)).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (count p x) w₀.le
  have y (k : Axis) := (sumCost (w (fineMark N) hr {locate x}) univ
    (fun i => ∑ f, term D₁ (x,i) f k)).trans (sum_le_sum (fun i _ => term₁ k i))
  refine (sum_le_sum (fun k _ => y k)).trans ?_
  simp [price,Axis]

end VacuumDensity
end Propagation
end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
