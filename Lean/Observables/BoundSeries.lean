import BoundPrice

/-!
# Pointwise evaluation with the physical fluctuation and the external source
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.BoundMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin n → A (TwoFields.Key l M J)) (q : Fin n → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

def value (s : Scale l m H) (t : ℝ) (X : Modes l M)
    (u : J → ℂ) (B : AbsoluteSeries.A (Key l M J)) : ℂ :=
  ∑' a : Live l M J, power (combined ((t / scaleHigh s) • (fun i => X i.1 i.2)) u) a.val *
    entry a.val B

lemma term (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t))
    (u : J → ℂ) (a : Letter l M J n) :
    TaylorLog.decorate external u (repay s p q) a * (high s p A q).term P X a =
      power (combined (atSource s P X) u) a.2.val * entry a.2.val (A a.1) := by
  have e (i : Free l M) : Input.clip P (X i) = X i := if_pos (by simpa using h i)
  simp only [TaylorLog.decorate,external,Input.term,e,high,repay,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_prod]
  rw [combined,TwoFields.both_power]
  erw [slot_product (TwoFields.high a.2.val) X,atSource,value_scaled]
  have z := actual_powers (R:=scaleHigh s) (p:=deg (TwoFields.high a.2.val)) (q:=0)
    P.tp rfl (power (fun i => X i.1 i.2) (TwoFields.high a.2.val)) (entry a.2.val (A a.1))
  simp only [pow_zero,Complex.ofReal_one,inv_one,one_mul] at z
  have y : (↑(exp (-(rateOut s*extent p q a))):ℂ) * (↑(exp (rateOut s*extent p q a)):ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one]
  rw [show ∀ w x b : ℂ,
      w * (exp (-(rateOut s*extent p q a)):ℂ) * (x * ((exp (rateOut s*extent p q a):ℂ) * b))
        = w * (x*b) from fun w x b => by linear_combination w*x*b*y]
  linear_combination power u (low a.2.val) * z

lemma series (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t))
    (u : J → ℂ) (i : Fin n) :
    YMCS.Marked.Rows.separate (high s p A q) Prod.fst P
      (TaylorLog.decorate external u (repay s p q)) i X = value s P.t X u (A i) := by
  unfold YMCS.Marked.Rows.separate
  have hi : Function.Injective (fun a : Live l M J => (i,a)) := fun _ _ e => congrArg Prod.snd e
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    rw [if_pos rfl,term _ _ _ _ _ X h]
    rfl
  rintro ⟨j,a⟩ H
  by_cases e : j = i
  · exact ⟨a,by rw [e]⟩
  · exact False.elim (H (if_neg e))

#print axioms term
#print axioms series

end YMCS.Torus.Vacuum.Slice.BoundMarks
