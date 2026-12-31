import JetRefineBill
import JetSplitWindow
/-!
# The integrated propagation error over the entire geometric sequence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

variable (q : t.Readings) (c : t.Expansions)

def forecast (i : Fin (h.n+1)) :=
  (q i).density + (t.fromBond i q c + t.fromRight i q c + t.fromLeft i q c)

def probeCost (r : Rule p) := r.meanSum + 2*r.pairSum

lemma probe_pos (r : Rule p) : 0 < probeCost r := by
  have := r.meanSum_pos
  have := r.pairSum_pos
  unfold probeCost
  positivity

lemma price (empty : t.Empty) (small : z ≤ 1) (i : Fin (h.n+1)) :
    |(q i).total - t.forecast q c i| ≤ probeCost r*z^3*(1/(t.frame (i.val+1)).scale) := by
  have a := (t.price_bond i q c empty small).trans (t.edge i).w.mean_bill
  have b := (t.price_right i q c).trans (t.edge i).w.pair_bill
  have d := (t.price_left i q c).trans (t.edge i).w.pair_bill
  rw [forecast,Split.Terms.total,add_sub_add_left_eq_sub,Split.Terms.incoming,
    add_sub_add_comm,add_sub_add_comm,← t.after i]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add a b)) d).trans ?_)
  have g := pow_le_pow_of_le_one t.positive.le small (show 3 ≤ (6:ℕ) by decide)
  have k := r.pairSum_pos
  have e := r.meanSum_pos
  have f := (t.edge i).w.fp
  have v := (t.edge i).w.prev.pos
  have l := (t.edge i).w.mono
  have w := t.positive
  refine le_trans (b:=probeCost r*z^3*(1/(t.edge i).w.β)) ?_ ?_
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g k.le)
      (by positivity : 0 ≤ 1/(t.edge i).w.β)
    unfold probeCost
    linarith only [h]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le f l)
    (mul_pos (probe_pos r) (pow_pos w _)).le

theorem summable_price (empty : t.Empty) (small : z ≤ 1) :
    ∑ i, |(q i).total - t.forecast q c i| ≤ 2*probeCost r*z^3 := by
  refine (sum_le_sum fun i _ => t.price q c empty small i).trans ?_
  rw [← mul_sum]
  have u := t.inverse_sum (m:=h.n+1) le_rfl
  rw [show prefixSet (h.n+1) (h.n+1) = univ by
    ext i; simp [in_prefix]; omega] at u
  have b := t.one_at (m:=h.n+1) le_rfl
  have a := (one_div_le_one_div_of_le one_pos b).trans_eq (div_one _)
  have g := u.trans (mul_le_mul_of_nonneg_left a (by norm_num))
  exact (mul_le_mul_of_nonneg_left g
    (mul_pos (probe_pos r) (pow_pos t.positive _)).le).trans_eq (by ring)

#print axioms price
#print axioms summable_price
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
