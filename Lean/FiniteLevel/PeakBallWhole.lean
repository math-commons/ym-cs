import PeakBallRegular
/-!
# Global physical norms and their triangle inequalities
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
variable {z D₀ : ℝ} {u : Uniform M}

def physicalMap (h : ℝ) : Uniform M →ₗ[ℝ] Sections M where
  toFun v := (h*√h) • WithLp.toLp 2 v
  map_add' v w := by
    change _ • (WithLp.toLp 2 v + WithLp.toLp 2 w : Sections M) = _
    rw [smul_add]
  map_smul' c v := by
    change _ • (c • WithLp.toLp 2 v : Sections M) = _
    rw [smul_comm]
    rfl

def whole (h : ℝ) (v : Uniform M) := ‖physicalMap h v‖

lemma whole_pos (h : ℝ) (v : Uniform M) : 0 ≤ whole h v := norm_nonneg _

lemma whole_add (h : ℝ) (v w : Uniform M) :
    whole h (v+w) ≤ whole h v + whole h w := by
  unfold whole
  rw [map_add]
  exact norm_add_le _ _

lemma whole_sub (h : ℝ) (v w : Uniform M) :
    whole h (v-w) ≤ whole h v + whole h w := by
  unfold whole
  rw [map_sub]
  exact norm_sub_le _ _

lemma whole_sum (h : ℝ) (v : α → Uniform M) :
    whole h (∑ a, v a) ≤ ∑ a, whole h (v a) := by
  unfold whole
  rw [map_sum]
  exact norm_sum_le _ _

lemma whole_scale (h a : ℝ) (v : Uniform M) : whole h (a • v) = |a| * whole h v := by
  unfold whole
  rw [map_smul,norm_smul,Real.norm_eq_abs]

lemma whole_sq (hh : 0 < h) (v : Uniform M) :
    whole h v ^ 2 = h^3 * ∑ x, ‖v x‖^2 := by
  change ‖(h*√h) • (WithLp.toLp 2 v : Sections M)‖^2 = _
  rw [norm_smul,mul_pow,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    mul_pow,Real.sq_sqrt hh.le,show h^2*h=h^3 by ring]
 

#print axioms whole_sum
#print axioms whole_sq

end YMCS.Peak.Lattice
