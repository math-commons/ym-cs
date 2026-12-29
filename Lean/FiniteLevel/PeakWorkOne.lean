import PeakWorkUpper
/-!
# Physical absolute mass and pairing with a bounded field
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}

def oneMass (h : ℝ) (w : Uniform M) := h^3 * ∑ x, ‖w x‖

lemma oneMass_add (hh : 0 < h) (w v : Uniform M) :
    oneMass h (w+v) ≤ oneMass h w + oneMass h v := by
  unfold oneMass
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => norm_add_le _ _) (by positivity)

lemma oneMass_smul (h a : ℝ) (w : Uniform M) :
    oneMass h (a • w) = |a| * oneMass h w := by
  unfold oneMass
  rw [mul_left_comm |a|]
  simp only [mul_sum,Pi.smul_apply,norm_smul,Real.norm_eq_abs]

lemma oneMass_slide (h : ℝ) (w : Uniform M) (y : Site M) :
    oneMass h (slide y w) = oneMass h w := by
  exact congrArg (fun a => h^3*a) (Equiv.sum_comp (Equiv.addRight y) (fun x => ‖w x‖))

lemma oneMass_pair (hh : 0 < h) {v w : Uniform M} (e : ‖v‖ ≤ b) :
    |pair h v w| ≤ b*oneMass h w := by
  rw [pair_sum hh,abs_mul,abs_of_pos (pow_pos hh 3),oneMass,mul_left_comm b]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun x _ => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans e) (norm_nonneg _))

theorem pairing_bound (hh : 0 < h) (hb : 0 ≤ b) (e : ∀ i, ‖F i‖ ≤ b)
    (a : ∀ i, oneMass h (D i) ≤ r) : |pairing h F D| ≤ 3*b*r := by
  unfold pairing
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _i : Axis, b*r)
    (sum_le_sum fun i _ => (oneMass_pair hh (e i)).trans (mul_le_mul_of_nonneg_left (a i) hb))
    (by simp [Axis,mul_assoc]))

#print axioms oneMass_slide
#print axioms pairing_bound

end YMCS.Peak.Lattice
