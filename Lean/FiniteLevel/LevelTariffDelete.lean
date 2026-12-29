import LevelTariffNear
import LevelTariffScaled
/-!
# Deletion with a proportional cost per mode
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P Q : ℂ} {B C : ℝ}
variable [LinearOrder ι]
variable {x : ℝ}
theorem deletion (p : 0 < x) (q : x ≤ 1/2) (ν : Measure E) [ν.IsAddHaarMeasure] (hr : 0 < r)
    (hd : Module.finrank ℝ E = 3) (small : ∀ i, row T i ≤ x/1048576) (A : Finset ι) :
    Within (2*x*A.card) (∫ x, Complex.exp ((scaled T hr p (by linarith)).sum A x) ∂Conditioned.product ν r) := by
  induction A using Finset.induction_on with
  | empty =>
    letI : IsProbabilityMeasure (Conditioned.law ν r) := Conditioned.prob ν hr
    letI : IsProbabilityMeasure (Conditioned.product (ι:=ι) ν r) := by
      unfold Conditioned.product
      infer_instance
    have e (x : ι → E) : (scaled T hr p (by linarith)).sum ∅ x = 0 := by
      unfold Data.sum
      refine (tsum_congr ?_).trans (tsum_zero (β:=Owners T) (α:=ℂ))
      intro i
      have z : ¬ (scaled T hr p (by linarith)).S i ⊆ ∅ := by
        change ¬ T.S i.1 ⊆ ∅
        simpa using (T.some i.1).ne_empty
      exact if_neg z
    simp [Within,e]
  | @insert i A hi ih =>
    have d := YMCS.Contour.physical ν (scaled T hr p (by linarith)) hr hd (fun x hx => Q_eq x hx)
      (charge T hr p (by linarith) small) (by change 1 * (1/1048576:ℝ) ≤ _; norm_num)
      (mem_insert_self i A)
    simp only [erase_insert hi,← Complex.exp_eq_exp_ℂ] at d
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show 2*x*((A.card:ℝ)+1) = 2*x+2*x*A.card by ring]
    apply nearby p q ih.nz _ ih
    apply first d.2.2.1
    exact d.2.2.2.trans (by change (Real.sqrt x)^2 ≤ x; rw [Real.sq_sqrt p.le])

#print axioms deletion

end Tariff

end YMCS.Level.PureGuard
