import ParityBareWords
/-!
# A volume-independent chart for the numerator Y of the insertion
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

def raw (t β : ℝ) :=
  (β/32) • ∑ i : Bool, ∑ j : Bool, ∑ u : Bool, ∑ w : Bool,
    diffSeries t (WilsonLoop.term x p.val.1 i j) (WilsonLoop.term x p.val.2 u w) rfl

theorem raw_read : FieldSeries t b (fun U => Y β U x p) (raw x p t β) := by
  intro u hu e
  simp only [raw,map_smul,map_sum,diff_read t b _ _ _ u hu e,
    clover_eq,combination,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_ofNat]

set_option maxHeartbeats 640000 in
theorem raw_price (ht : 0 ≤ t) (hβ : 0 ≤ β) : ‖raw x p t β‖ ≤ β * limitCost t := by
  let f (i j u w : Bool) :=
    diffSeries t (WilsonLoop.term x p.val.1 i j) (WilsonLoop.term x p.val.2 u w) rfl
  have aux : ‖∑ i, ∑ j, ∑ u, ∑ w, f i j u w‖ ≤
      ∑ _i : Bool, ∑ _j : Bool, ∑ _u : Bool, ∑ _w : Bool, 2 * limitCost t := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun w _ =>
      diff_bound ht (WilsonLoop.term x p.val.1 i j) (WilsonLoop.term x p.val.2 u w) rfl
        (length_leaf x p.val.1 i j) (length_leaf x p.val.2 u w))
  rw [raw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ β/32)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def analytic (t β : ℝ) := restrictSeries x (raw x p t β)

theorem reads : FieldSeries t b (fun U => Y β U x p) (analytic x p t β) :=
  restrict_Y x _ p (raw_read x p)

theorem analytic_price (hr : 0 ≤ r) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    cost (siteCost r hr x) (analytic x p t β) ≤ β * (Real.exp (r*6) * limitCost t) :=
  (restrict_price x _ hr).trans ((mul_le_mul_of_nonneg_left (raw_price x p ht hβ)
    (Real.exp_pos _).le).trans_eq (by ring))

#print axioms reads
#print axioms analytic_price
end YMCS.Torus.ParityClover.Bare
end
