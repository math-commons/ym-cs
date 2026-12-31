import JetRelayConnected
import JetRelayMark
/-!
# A summable expansion for the individual marks at any retained point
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

lemma inverse_step (i : Fin (h.n+1)) :
    1/(t.frame (i.val+1)).scale ≤ 2*(1/(t.frame (i.val+1)).scale - 1/(t.frame i).scale) := by
  rw [← t.before i,← t.after i]
  exact (t.edge i).w.inverse_step

lemma inverse_sum {m : ℕ} (hm : m ≤ h.n+1) :
    ∑ i ∈ prefixSet (h.n+1) m, 1/(t.frame (i.val+1)).scale ≤ 2*(1/(t.frame m).scale) := by
  have g : 0 < (t.frame 0).scale := by
    have y : (t.edge 0).first = t.frame 0 := t.before 0
    rw [← y]
    exact (t.edge 0).w.prev.pos
  refine (sum_le_sum fun i _ => t.inverse_step i).trans ?_
  rw [← mul_sum,telescope hm (fun j => 1/(t.frame j).scale)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
def drift (v : t.Expansions) (j : Fin 2) (i : Fin (h.n+1)) :=
  (v i).markAt j 10 (y.point i).val

lemma mark_step (v : t.Expansions) (j : Fin 2) (i : Fin (h.n+1)) (q : i.val < m) :
    ‖y.mark j (i.val+1) - y.mark j i - y.drift v j i‖ ≤
      r.markPrice*z^3*(1/(t.frame (i.val+1)).scale) := by
  rw [y.mark_out,y.mark_in j i q,← t.after i]
  exact (t.edge i).w.single_estimate _ _ (v i) (t.edge i).exactStep (y.point i).property j

theorem individual (hm : m ≤ h.n+1) (v : t.Expansions) (j : Fin 2) :
    ‖y.mark j m - y.mark j 0 - ∑ i ∈ prefixSet (h.n+1) m, y.drift v j i‖ ≤
      r.markPrice*z^3*(2*(1/(t.frame m).scale)) := by
  rw [← telescope hm (y.mark j),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i q => y.mark_step v j i ((in_prefix i).mp q)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (t.inverse_sum hm)
    (mul_nonneg r.markPrice_pos.le (pow_nonneg t.positive.le _))

#print axioms inverse_sum
#print axioms individual
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
