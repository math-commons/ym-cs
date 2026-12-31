import JetRefineMass
/-!
# A summable inverse-power estimate, uniform up to the last stage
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

lemma weighted_sum {m : ℕ} (hm : m ≤ h.n+1) (small : z ≤ 1) :
    ∑ i ∈ prefixSet (h.n+1) m, r.major 16 (h.x i) / (t.frame (i.val+1)).scale^16 ≤
      2*r.lump * z^3 / (t.frame m).scale^10 := by
  have u (i : Fin (h.n+1)) :
      r.major 16 (h.x i) / (t.frame (i.val+1)).scale^16 ≤
        r.lump*z^3 / (t.frame (i.val+1)).scale^10 := by
    rw [h.physical.spacing i,t.output]
    exact r.major_small t.positive small (t.one_at i.isLt)
  refine (sum_le_sum (fun i _ => u i)).trans ?_
  have c := mul_le_mul_of_nonneg_left (t.prefix_single hm 9)
    (mul_pos r.lump_pos (pow_pos t.positive 3)).le
  simp only [mul_sum,← mul_div_assoc,mul_one] at c
  exact c.trans_eq (by ring)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
variable (v : t.Expansions) (q : t.Readings) (small : z ≤ 1)
include small

theorem fine_bond (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - y.sumBond v 16‖ ≤ 2*(2*r.lump * z^3 / (t.frame m).scale^10) := by
  have u : (t.frame 0).state.ψ = fun _ => 0 := empty
  have a : y.bond 0 = 0 := by rw [bond,Frame.bond,u]
  rw [← sub_zero (y.bond m),← a,← telescope hm y.bond,sumBond,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i q =>
    y.high_step v 16 i ((in_prefix i).mp q)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (t.weighted_sum hm small) (by norm_num)

theorem fine_ref (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.reference m hm - ∑ i ∈ prefixSet (h.n+1) m, y.correction q 16 i‖ ≤
      2*(2*r.lump * z^3 / (t.frame m).scale^10) := by
  rw [y.stationary_sum hm empty,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => y.real_price q 16 i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (t.weighted_sum hm small) (by norm_num)

theorem fine_deviation (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - y.reference m hm - y.deviation q 16 v‖ ≤
      8*r.lump * z^3 / (t.frame m).scale^10 := by
  rw [deviation,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (y.fine_bond v small hm empty) (y.fine_ref q small hm empty)).trans_eq
      (by ring))


#print axioms weighted_sum
#print axioms fine_deviation

end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
