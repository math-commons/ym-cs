import ParityBareRead
/-!
# A uniform analytic budget for a bare clover

Use the exact difference of two closed Wilson words for every pair
of leaves. Each word uses at most sixteen links.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open WilsonLoop YMCS.LatticePaths
open WilsonLoop.Marked.Ball (series series_read series_price centeredWord)
variable (x : Site N) (p : Label)

lemma length_leaf (i : Axis) (s u : Bool) : (WilsonLoop.term x i s u).word.length ≤ 8 := by
  cases s <;> cases u <;> simp [WilsonLoop.term,petal,lasso,arm,Links.backward,WilsonLoop.plaquette,rectangle,
    WilsonLoop.forward]

def limitCost (t : ℝ) := (Real.exp (32*t) - 1)^2

lemma word_bound (ht : 0 ≤ t) (C : Contour N) (hc : C.word.length ≤ 16) :
    ‖series t C‖ ≤ limitCost t := by
  have y : (C.word.length:ℝ) ≤ 16 := by exact_mod_cast hc
  refine (series_price C ht).trans ?_
  unfold WilsonLoop.Marked.Ball.charge limitCost
  apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  exact sub_le_sub (Real.exp_le_exp.mpr (by nlinarith only [ht,y])) le_rfl

def diffSeries (t : ℝ) (C D : Contour N) (h : C.point = D.point) :=
  series t (C.chain D.reverse h) - series t (C.chain D h)

theorem diff_bound (ht : 0 ≤ t) (C D : Contour N) (h : C.point = D.point)
    (hc : C.word.length ≤ 8) (hd : D.word.length ≤ 8) :
    ‖diffSeries t C D h‖ ≤ 2 * limitCost t := by
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (word_bound ht _ ?_) (word_bound ht _ ?_))
  · simp only [Contour.chain,Contour.reverse,Links.backward,List.length_append,List.length_map,
      List.length_reverse]
    omega
  simp only [Contour.chain,List.length_append]
  omega

theorem diff_read (t b : ℝ) (C D : Contour N) (h : C.point = D.point) :
    FieldSeries t b (difference C D h) (diffSeries t C D h) := by
  intro u hu e
  rw [diffSeries,map_sub,series_read t b _ u hu e,series_read t b _ u hu e,
    centeredWord,centeredWord,sub_sub_sub_cancel_right]
  rfl

#print axioms diff_read
#print axioms diff_bound
end YMCS.Torus.ParityClover.Bare
end
