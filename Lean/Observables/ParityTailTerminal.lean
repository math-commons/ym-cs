import ParityTailOrbit
import ParityTailCancel
/-!
# The terminal plaquette covariance on the stopping grid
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
open Real
variable {q : Setup l τ 0} {C : ℝ}

lemma product {s b x y a h : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hx : |x| ≤ C / s^2 * a) (hy : |y| ≤ C / s^2 * a) (k : b*a^2 ≤ h) :
    s*b * |x*y| ≤ C^2 * h / s^3 := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg _)
    ((abs_nonneg _).trans hx)) (mul_pos hs hb).le).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (sq_nonneg C)) (by positivity))
  field_simp
  exact le_of_eq (by ring)

open Module

def stopCost (M : Shape) (τ C : ℝ) :=
  (finrank ℝ (Ambient M) : ℝ) * (C^2 * (sectionCost M / Schur.floorMetric τ))

theorem sum_stop {β : ℝ} {U : Schur.Cov M} {s : ℝ}
    (hs : 0 < s) (r : Schur.Orbit τ M β U) (ht : 0 < τ)
    (a : Terminal β U → Face N → ℝ)
    (k : ∀ z f, |a z f| ≤ C / s^2 * ‖representative (terminal β U z)‖)
    (x y : Face N) :
    |s*β * ∑ i, a (stdOrthonormalBasis ℝ (Terminal β U) i) x *
        a (stdOrthonormalBasis ℝ (Terminal β U) i) y| ≤ stopCost M τ C / s^3 := by
  have hb := (Schur.history (r.history ht)).1
  let b := stdOrthonormalBasis ℝ (Terminal β U)
  have h (i) := product hs hb (k (b i) x) (k (b i) y)
    (terminal_size r ht (b i) (b.orthonormal.1 i).le)
  rw [abs_mul,abs_of_pos (mul_pos hs hb)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (mul_pos hs hb).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,stopCost,← mul_div_assoc]
  have d : finrank ℝ (Terminal β U) ≤ finrank ℝ (Ambient M) :=
    Submodule.finrank_le (Terminal β U)
  have p : 0 ≤ sectionCost M := by unfold sectionCost mapCost; exact sq_nonneg _
  have t := Schur.floor_pos ht
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast d) (by positivity)) (by positivity)

end Transport
open Transport Module
namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (T : t.Cores)
variable {q : Setup l τ 0} {C : ℝ}

abbrev EndNoise := Terminal (t.frame (h.n+1)).scale ((t.schur ht T).cov (h.n+1))

def endColumn (z : t.EndNoise ht T) :=
  Assembly.Smoothing.MatrixData.diff (Transport.links (t.fromLast
    (Frame.pullTangent (t.after (Fin.last h.n)) (terminal _ _ z))))

def endCov (x y : Face (t.edge 0).first.grid) :=
  (t.frame 0).scale * ∑ i, t.endColumn ht T (stdOrthonormalBasis ℝ (t.EndNoise ht T) i) x *
    t.endColumn ht T (stdOrthonormalBasis ℝ (t.EndNoise ht T) i) y

theorem terminal_covariance (k : Transport.Priced q C) (x y : Face (t.edge 0).first.grid) :
    |t.endCov ht T x y| ≤ stopCost (t.frame (h.n+1)).grid τ C / ((l.val:ℝ)^(h.n+1))^3 := by
  rw [endCov,t.last_ratio]
  refine sum_stop (by positivity) (t.orbit ht T _ le_rfl) ht (t.endColumn ht T) ?_ x y
  intro z f
  rw [endColumn,← t.terminal_curl ht]
  exact (plain t.reaches_last k _ f).trans_eq (by rw [rep_norm]; rfl)

theorem end_cancel (f : Face (t.edge 0).first.grid) (i j c : Axis) :
    ∑ x : Site (t.edge 0).first.grid, t.endCov ht T f (Transport.plaquette x i j c) = 0 := by
  unfold endCov
  rw [← mul_sum,sum_comm]
  suffices ∀ u : t.EndNoise ht T, ∑ x : Site (t.edge 0).first.grid, t.endColumn ht T u f *
      t.endColumn ht T u (Transport.plaquette x i j c) = 0 by
    simp_rw [this,sum_const_zero,mul_zero]
  intro u
  rw [← mul_sum]
  unfold endColumn
  rw [sum_diff,mul_zero]

#print axioms Transport.sum_stop
#print axioms terminal_covariance
#print axioms end_cancel
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
