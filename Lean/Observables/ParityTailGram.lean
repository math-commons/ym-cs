import ParityTailPulse
/-!
# Summing the two localized legs of a transported covariance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open YMCS.Descent.First Real
variable {q : Setup l τ 0} {C μ D : ℝ}
open Torus.Prediction Torus.ParityClover YMCS.Triple
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {γ : ℝ}

def gram (β : ℝ) (a : Free l M → Axis → Face N → ℝ) (x y : Face N) :=
  β * ∑ j, ∑ c, a j c x * a j c y

lemma pair {x y z : Site M} {a b B : ℝ} (m : 0 ≤ μ)
    (h : |a| ≤ B * exp (-μ * siteGap x z)) (k : |b| ≤ B * exp (-μ * siteGap y z)) :
    |a*b| ≤ B^2 * exp (-(μ/2) * siteGap x y) * exp (-(μ/2) * siteGap x z) := by
  rw [abs_mul]
  refine (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)).trans ?_
  rw [mul_mul_mul_comm,← pow_two B,mul_assoc (B^2),← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
  have t := dist_triangle (locate x) (locate z) (locate y)
  rw [dist_comm (locate z)] at t
  have e := mul_le_mul_of_nonneg_left t m
  have d := mul_nonneg m (dist_nonneg (x:=locate y) (y:=locate z))
  unfold WilsonLoop.Marked.Ball.Slot.PairSum.gap
  linarith only [e,d]

theorem gram_bound {β B : ℝ} (b : 0 ≤ β) (m : 0 < μ)
    (a : Free l M → Axis → Face N → ℝ) (o : Site N → Site (Cells.fine l M))
    (k : ∀ j c x, |a j c x| ≤ B * exp (-μ * siteGap (o (feet x)) j.val.1))
    (x y : Face N) :
    |gram β a x y| ≤ β * B^2 * (3 * RootCount.price 3 (μ/2) 0) *
      exp (-(μ/2) * siteGap (o (feet x)) (o (feet y))) := by
  let U := B^2 * exp (-(μ/2) * siteGap (o (feet x)) (o (feet y)))
  have t : ∀ j : Free l M, |∑ c, a j c x * a j c y| ≤
      3 * U * exp (-(μ/2) * siteGap (o (feet x)) j.val.1) := by
    intro j
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c (_ : c ∈ univ) =>
      pair m.le (k j c x) (k j c y))).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp [U,Axis,mul_assoc]
  rw [gram,abs_mul,abs_of_nonneg b]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun j _ => t j))) b).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shell (l:=l) (M:=M) (half_pos m) (o (feet x))) (by unfold U; positivity)) b).trans_eq ?_
  unfold U
  ring

lemma shell_pos (m : 0 < μ) : 0 < RootCount.price 3 μ 0 := by
  have d : 0 < 1 - exp (-μ/3) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold RootCount.price
  positivity

lemma rescale {A u v S : ℝ} (m : 0 ≤ μ) (a : 0 ≤ A) (t : 0 < S)
    (e : (u+12)/S ≤ v+12) :
    A * exp (-(μ/2)*v) ≤ A * exp (6*μ) * exp (-(μ/2)*(u/S)) := by
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) a
  have d : u/S ≤ v+12 := (div_le_div_of_nonneg_right (by linarith : u ≤ u+12) t.le).trans e
  linarith only [mul_le_mul_of_nonneg_left d m]

#print axioms gram_bound
#print axioms rescale
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
