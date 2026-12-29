import PeakFlatKeep
/-!
# A maximizing plaquette gives a large raw dual component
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
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

lemma lost_scalar (g : SU) :
    g.val - 1 - project (g.val - 1) =
      -(1/2:ℝ) • (star (g.val-1)*(g.val-1)) := by
  change g.val - 1 - (1/2:ℝ) • (g.val-1-star (g.val-1)) = _
  have a : star g.val * g.val = 1 :=
    show (g⁻¹*g).val = 1 by rw [inv_mul_cancel]; rfl
  rw [star_sub,star_one,sub_mul,mul_sub,a,mul_one,one_mul]
  module

theorem sine_lower (g : SU) :
    op.d g 1 - (1/2:ℝ)*(op.d g 1)^2 ≤ ‖sine g‖ := by
  have e := norm_sub_le_norm_sub_add_norm_sub (g.val-1) (project (g.val-1)) 0
  rw [sub_zero,sub_zero,lost_scalar,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),CStarRing.norm_star_mul_self,
    project_sine,lie_isometry] at e
  change ‖g.val-1‖ - (1/2:ℝ)*‖g.val-1‖^2 ≤ _
  linarith only [e]

def Attains (U : Field M) (h : ℝ) (o : Site M) (i : Axis) :=
  op.d (Torus.face U o (i+1) (i+2)) 1 = h^2

theorem Attains.height (f : Attains U h o i) (hh : 0 < h) (a : h ≤ 1/2) :
    3/4 ≤ ‖dual U h i o‖ := by
  have e := sine_lower (Torus.face U o (i+1) (i+2))
  unfold Attains at f
  rw [f] at e
  rw [dual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),inv_pow,
    le_inv_mul_iff₀ (by positivity : 0 < h^2)]
  linarith only [e,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le a 2) (sq_nonneg h),
    sq_nonneg h]

#print axioms sine_lower
#print axioms Attains.height

end YMCS.Peak.Lattice
