import JetRefineReal
import JetRefineMark
/-!
# Propagating the complex deviation from the real covariance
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

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
variable (q : t.Readings) (n : ℕ)

def correction (i : Fin (h.n+1)) :=
  let f := (t.tests i).ref.truncate (q i).realPair n
  f (y.point i).val - f 0

lemma real_price (i : Fin (h.n+1)) :
    ‖y.realSource i - y.correction q n i‖ ≤
      2*(r.major n (h.x i) / (t.frame (i.val+1)).scale^n) := by
  have h := (t.tests i).ref.truncated_center (q i).realPair (x:=(y.point i).val)
    n (y.point i).property
  refine h.trans ?_
  rw [t.ratio_eq,← t.after i]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine ((t.edge i).w.high_pair (t.edge i).d n).trans ?_
  have b := (t.edge i).w.fp
  have u := r.mean_pos n
  have a := (t.edge i).w.xp
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem high_reference (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.reference m hm - ∑ i ∈ prefixSet (h.n+1) m, y.correction q n i‖ ≤
      2*(r.mass n / (t.frame m).scale^n) := by
  rw [y.stationary_sum hm empty,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => y.real_price q n i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (t.prefix_mass hm n) (by norm_num)

def deviation (v : t.Expansions) :=
  y.sumBond v n - ∑ i ∈ prefixSet (h.n+1) m, y.correction q n i

theorem high_deviation (v : t.Expansions) (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - y.reference m hm - y.deviation q n v‖ ≤
      4*r.mass n / (t.frame m).scale^n := by
  rw [deviation,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (y.high_connected v n hm empty) (y.high_reference q n hm empty)).trans_eq
      (by ring))

#print axioms high_deviation

end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
