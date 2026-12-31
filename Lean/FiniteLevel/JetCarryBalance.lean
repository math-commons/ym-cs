import JetCarryFusion
/-!
# Closing the propagation inequalities with scale-independent constants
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
open YMCS.Curvature.Scales


namespace Rule
variable (r : Rule p) {z : ℝ}
def costAfter (β b : ℝ) := b / (l.val:ℝ)^4 +
  r.B * (weight b * (correctionPrice p / (β/l.val)))

def fresh (z F : ℝ) := r.pairFactor * units z F * ((z*F)^3 * exp (-(3*r.c*(z*F))))

lemma advance (hz : 0 < z) (h : r.threshold ≤ β/l.val) (d : ℝ) (hd : 0 ≤ d) :
    r.costAfter β (d * units z β * r.mult β) ≤
      d * units z (β/l.val) * r.mult (β/l.val) := by
  have u := r.floor.trans_le (r.threshold_floor.trans h)
  have e := mul_le_mul_of_nonneg_left (r.step_mult h)
    (mul_nonneg hd (units_pos hz u).le)
  refine le_trans (le_of_eq ?_) e
  rw [costAfter,weight,units_scale l z β]
  field_simp

lemma leaf_step (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    r.costAfter β (r.leaf z β) ≤ r.leaf z (β/l.val) :=
  r.advance hz h r.D r.size.le

lemma absorb (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    r.B * r.fresh z (β/l.val) ≤
      r.H * units z (β/l.val) * r.mult (β/l.val) *
        (exp (-(r.c*(z*(β/l.val)))) - exp (-(r.c*(z*β))) ) := by
  have u := r.floor.trans_le (r.threshold_floor.trans h)
  have t := units_pos hz u
  have a := r.pos
  have f := r.pair_pos
  have w := fusion_gap r.decay (mul_pos hz u).le (r.scales hz h)
  have m := mul_le_mul_of_nonneg_left w
    (show 0 ≤ r.B * r.pairFactor * units z (β/l.val) by positivity)
  have gap : 0 ≤ exp (-(r.c*(z*(β/l.val)))) - exp (-(r.c*(z*β))) :=
    sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (mul_pos hz u).le (by norm_num : (1:ℝ) ≤ 2)).trans
        (r.scales hz h)) r.decay.le)))
  have := r.H_pos
  calc
    _ ≤ r.H * units z (β/l.val) *
        (exp (-(r.c*(z*(β/l.val)))) - exp (-(r.c*(z*β)))) := by
      unfold fresh H
      refine le_trans (le_of_eq ?_) (m.trans_eq ?_) <;> ring
    _ ≤ _ := by
      rw [mul_right_comm _ (r.mult _)]
      exact le_mul_of_one_le_right (by positivity) (r.mult_bounds h).1

theorem bond_step (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    r.costAfter β (r.bond z β) + r.B * r.fresh z (β/l.val) ≤
      r.bond z (β/l.val) := by
  have e := mul_le_mul_of_nonneg_right (r.advance hz h r.H r.H_pos.le)
    (exp_pos (-(r.c*(z*β)))).le
  refine le_trans (le_of_eq ?_) ((add_le_add e (r.absorb hz h)).trans_eq ?_)
  · unfold bond costAfter weight
    ring
  unfold bond
  ring

#print axioms leaf_step
#print axioms bond_step
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
