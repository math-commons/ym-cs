import PeakLocalWalk
/-!
# One translated mass estimate without fixing gauge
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
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}

def Reach (h R : ℝ) (y : Site M) :=
  ∃ ω : List Axis, offset M ω = y ∧ ω.length*h ≤ R

def pile (A : Finset (Site M)) (v : Sections M) (y : Site M) :=
  ∑ x ∈ A, ‖v (x+y)‖^2

lemma full_pos (h : ℝ) (U : Field M) (V : Axis → Sections M) :
    0 ≤ full h (transport U) V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma sq_sub_pair (v w : Colour.Triple) : ‖v‖^2 ≤ 2*‖w-v‖^2 + 2*‖w‖^2 := by
  have a := norm_sub_le (w-v) w
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at a
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) a 2, sq_nonneg (‖w-v‖ - ‖w‖)]

theorem Reach.pile_le (f : Reach h R y) (hh : 0 < h) (U : Field M)
    (V : Axis → Sections M) (i : Axis) (A : Finset (Site M)) :
    pile A (V i) 0 ≤ 2*R^2*full h (transport U) V + 2*pile A (V i) y := by
  obtain ⟨z,rfl,a⟩ := f
  let w := walk U (V i) z
  have e := (walk_le U hh V i z).trans (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _))
  have e₂ := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt (full_pos h U V)] at e₂
  have key : ∑ x ∈ A, ‖(w-V i) x‖^2 ≤ R^2*full h (transport U) V := by
    rw [PiLp.norm_sq_eq_of_L2] at e₂
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => sq_nonneg _)).trans e₂
  rw [mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left key (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (2*pile A (V i) (offset M z))))
  rw [pile,pile,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [add_zero,← endpoint U,PiLp.sub_apply]
  exact sq_sub_pair _ _

#print axioms Reach.pile_le

end YMCS.Peak.Lattice
