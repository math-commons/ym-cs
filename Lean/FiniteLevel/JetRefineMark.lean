import JetRefineScales
/-!
# High orders for the deviation of the individual marks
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

def markMass (r : Rule p) (n : ℕ) (z : ℝ) := 2*(r.K * powerPrice p.ε (2*(4+n)) * z^3)

lemma prefix_single {m : ℕ} (hm : m ≤ h.n+1) (n : ℕ) :
    ∑ i ∈ prefixSet (h.n+1) m, 1 / (t.frame (i.val+1)).scale^(n+1) ≤
      2 / (t.frame m).scale^(n+1) := by
  have b := one_pos.trans_le (t.one_at hm)
  calc
    _ ≤ ∑ i ∈ prefixSet (h.n+1) m,
        (1 / (t.frame (i.val+1)).scale) / (t.frame m).scale^n := by
      apply sum_le_sum
      intro i hi
      have d := one_pos.trans_le (t.one_at i.isLt)
      rw [pow_succ',← div_div]
      exact t.lower_power hm ((in_prefix i).mp hi) n (by positivity)
    _ ≤ _ := by
      rw [← sum_div]
      exact (div_le_div_of_nonneg_right (t.inverse_sum hm) (by positivity :
        0 ≤ (t.frame m).scale^n)).trans_eq (by rw [pow_succ]; field_simp)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
variable (v : t.Expansions) (n : ℕ) (j : Fin 2)

def moveMark (i : Fin (h.n+1)) := (v i).markAt j (2*(4+n)) (y.point i).val

lemma high_single (i : Fin (h.n+1)) (q : i.val < m) :
    ‖y.mark j (i.val+1) - y.mark j i - y.moveMark v n j i‖ ≤
      r.K * powerPrice p.ε (2*(4+n)) * z^3 / (t.frame (i.val+1)).scale^n := by
  rw [y.mark_out,y.mark_in j i q,← t.after i]
  let w := (t.edge i).w
  let d := (t.edge i).d
  let x := (y.point i).val
  have a := ((v i).mark_estimate (u:=x) (y.point i).property j (4+n)).trans
    (w.high_mark d j n)
  change ‖(t.edge i).e.φ j (expPoint p.t x) - d.φ j (w.lift (expPoint p.t x)) - _‖ ≤ _
  rw [(t.edge i).exactStep.raw _ _ (in_patch ⟨x,(y.point i).property,rfl⟩),
    w.edge.center.read (d.regular j).2 (y.point i).property]
  exact a

def sumMark := y.mark j 0 - ((y.mark j 0).re:ℂ) +
  ∑ i ∈ prefixSet (h.n+1) m, y.moveMark v n j i

theorem high_individual (hm : m ≤ h.n+1) :
    ‖y.mark j m - ((y.mark j 0).re:ℂ) - y.sumMark v (n+1) j‖ ≤
      markMass r (n+1) z / (t.frame m).scale^(n+1) := by
  rw [sumMark,← sub_sub,sub_sub_sub_cancel_right,← telescope hm (y.mark j),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i q =>
    y.high_single v (n+1) j i ((in_prefix i).mp q)).trans ?_)
  have g := r.K_pos
  have k := t.positive
  have a := powerPrice_pos p.room.scale (2*(4+(n+1)))
  have b := mul_le_mul_of_nonneg_left (t.prefix_single hm n)
    (by positivity : 0 ≤ r.K * powerPrice p.ε (2*(4+(n+1))) * z^3)
  simp only [mul_sum,← mul_div_assoc,mul_one] at b
  exact b.trans_eq (by unfold markMass; ring)

#print axioms high_individual

end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
