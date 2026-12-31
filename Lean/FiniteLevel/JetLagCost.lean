import JetLagEvaluate
/-!
# One uniform error term for the finite source sums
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
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
variable (q : t.Readings) (c : t.Expansions)


variable (v : t.Views n)

def shortProbe := t.lagMean i hn q c v + t.lagRight i hn c v + t.lagLeft i hn c v

theorem compute_cost (small : z ≤ 1) :
    |(t.partialInput i hn).base (v i hn) - t.shortProbe i hn q c v| ≤
      2*probeCost r*z^3*(1/(t.frame (i.val+1)).scale) := by
  have a := (t.double_mean i hn q c v small).trans
    (mul_le_mul_of_nonneg_left (t.edge i).w.mean_bill (by norm_num))
  have b := (t.double_right i hn c v).trans
    (mul_le_mul_of_nonneg_left (t.edge i).w.pair_bill (by norm_num))
  have d := (t.double_left i hn c v).trans
    (mul_le_mul_of_nonneg_left (t.edge i).w.pair_bill (by norm_num))
  rw [shortProbe,Split.Partial.base,add_sub_add_comm,add_sub_add_comm,← t.after i]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add a b)) d).trans ?_)
  have g := pow_le_pow_of_le_one t.positive.le small (show 3 ≤ (6:ℕ) by decide)
  have k := r.pairSum_pos
  have e := r.meanSum_pos
  have f := (t.edge i).w.fp
  have v := (t.edge i).w.prev.pos
  have l := (t.edge i).w.mono
  have w := t.positive
  refine le_trans (b:=2*probeCost r*z^3*(1/(t.edge i).w.β)) ?_ ?_
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g k.le)
      (by positivity : 0 ≤ 1/(t.edge i).w.β)
    unfold probeCost
    linarith only [h]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le f l)
    (mul_pos (mul_pos (by norm_num) (probe_pos r)) (pow_pos w _)).le

theorem recent_cost (small : z ≤ 1) :
    |t.retained i n - t.shortProbe i hn q c v| ≤
      2*excess (r:=r) (h:=h) i + 2*probeCost r*z^3*(1/(t.frame (i.val+1)).scale) := by
  rw [retained,dif_pos hn]
  have h := ((t.partialInput i hn).error (v i hn)).trans
    (mul_le_mul_of_nonneg_left (t.excess_at i) (by norm_num))
  exact (abs_sub_le _ _ _).trans (add_le_add h (t.compute_cost i hn q c v small))

#print axioms compute_cost
#print axioms recent_cost
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
