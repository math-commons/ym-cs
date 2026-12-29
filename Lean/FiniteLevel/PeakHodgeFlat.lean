import PeakBallNegative
/-!
# Flat shifts in physical square norm and their transposes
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
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}

def delta (i : Axis) (w : Uniform M) := jump (Prediction.d M i) w
def deltaStar (i : Axis) (w : Uniform M) := jump (-Prediction.d M i) w
def pair (h : ℝ) (w v : Uniform M) := ⟪physicalMap h w,physicalMap h v⟫
def plain (M : Shape) (i : Axis) := transport (fun _ => 1 : Field M) i

lemma plain_at (i : Axis) (v : Sections M) (x : Site M) :
    plain M i v x = v (x + Prediction.d M i) := adj_one _

lemma plain_order (i j : Axis) (v : Sections M) :
    plain M i (plain M j v) = plain M j (plain M i v) := by
  ext x
  rw [plain_at,plain_at,plain_at,plain_at,add_right_comm x]

lemma physical_at (h : ℝ) (v : Uniform M) (x : Site M) :
    physicalMap h v x = (h*√h) • v x := rfl

lemma delta_image (h : ℝ) (i : Axis) (v : Uniform M) :
    physicalMap h (delta i v) = D 1 (plain M i) (physicalMap h v) := by
  ext x
  rw [D,inv_one,one_smul,PiLp.sub_apply,plain_at,physical_at,physical_at,physical_at,
    delta,jump,smul_sub]

lemma deltaStar_image (h : ℝ) (i : Axis) (v : Uniform M) :
    physicalMap h (deltaStar i v) = D 1 (plain M i).symm (physicalMap h v) := by
  apply (plain M i).injective
  rw [D,inv_one,one_smul,map_sub,LinearIsometryEquiv.apply_symm_apply]
  ext x
  rw [PiLp.sub_apply,plain_at,plain_at,physical_at,physical_at,physical_at,
    deltaStar,jump,add_neg_cancel_right,smul_sub]

theorem flat_pair (h : ℝ) (i j : Axis) (w u : Uniform M) :
    pair h (deltaStar i w) (deltaStar j u) = pair h (delta j w) (delta i u) := by
  rw [pair,pair,deltaStar_image,deltaStar_image,delta_image,delta_image]
  have e := Shift.cross 1 (plain M i) (plain M j) (physicalMap h w) (physicalMap h u)
  rw [Shift.comm,plain_order i j,sub_self,smul_zero,inner_zero_right,neg_zero] at e
  exact sub_eq_zero.mp e

#print axioms delta_image
#print axioms flat_pair

end YMCS.Peak.Lattice
