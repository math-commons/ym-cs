import PeakLatticeBracket
/-!
# A full derivative bound from the sine stability inequality on SU(2) links
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
def sineTerm (U : Field M) (h : ℝ) (V : Axis → Sections M) :=
  ∑ i, ∑ j, ∑ x, (h⁻¹)^2 * ⟪sine (Torus.face U x i j),lieBracket (V i x) (V j x)⟫

theorem Cap.replace (f : Cap U h) (hh : 0 < h) (hv : ∀ i, ‖V i‖ ≤ r) :
    sineTerm U h V - Shift.center h (transport U) V ≤ 18*h^2*r^2 := by
  have hr := (norm_nonneg _).trans (hv 0)
  unfold sineTerm Shift.center
  simp only [← act_inner,← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, r*(2*h^2*r) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [neg_sub_neg,← inner_sub_right]
      have y₀ := (f.bracket hh i j (V j)).trans
        (mul_le_mul_of_nonneg_left (hv j) (by positivity))
      exact (real_inner_le_norm _ _).trans (mul_le_mul (hv _) y₀ (norm_nonneg _) hr)
    _ = _ := by simp [Axis]; ring

theorem Cap.full_bound (f : Cap U h) (hh : 0 < h) (hv : ∀ i, ‖V i‖ ≤ r)
    (test : -δ ≤ m * exterior h (transport U) V + sineTerm U h V) :
    full h (transport U) V ≤
      2*((1+m)*exterior h (transport U) V + ‖Shift.div h (transport U) V‖^2 + δ) +
        5220*h^2*r^2 := by
  have z₀ : -(δ+18*h^2*r^2) ≤ m * exterior h (transport U) V + Shift.center h (transport U) V :=
    by linarith only [test,f.replace hh hv]
  refine (stable hh (by norm_num) hv (f.curve hh) z₀).trans_eq ?_
  simp [shiftCost,Axis]
  ring

#print axioms Cap.replace
#print axioms Cap.full_bound

end YMCS.Peak.Lattice
