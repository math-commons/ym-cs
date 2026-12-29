import PeakFlatDrift
/-!
# Covariant transport keeps a reference color close across both boxes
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

def LinkCap (U : Field M) (h G : ℝ) := ∀ x i, op.d (U (x,i)) 1 ≤ G*h
def paint (M : Shape) (v : Colour.Triple) : Uniform M := fun _ => v

lemma LinkCap.single (f : LinkCap U h G) (hh : 0 < h) (hg : 0 ≤ G)
    (v : Colour.Triple) (a : ‖v‖ ≤ 1) (i : Axis) :
    ‖direct U i (paint M v) - paint M v‖ ≤ 2*(G*h) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [Pi.sub_apply,direct_at]
  exact (turn_small (U (x,i)) v).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (f x i) (by norm_num : (0:ℝ) ≤ 2)) a
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

theorem LinkCap.constant (f : LinkCap U h G) (hh : 0 < h) (hg : 0 ≤ G)
    (z : Width U h t n) (v : Colour.Triple) (a : ‖v‖ ≤ 1) (i : Axis) :
    let B := box (direct U) n
    let w := paint M v
    ‖direct U i (B (B w))-w‖ ≤ 28*G*t := by
  intro B w
  have e := f.single hh hg v a
  have b₀ := drift_box z.pos (by positivity) U w e
  have c : ‖B (B w)-B w‖ ≤ ‖B w-w‖ := by
    rw [← map_sub]
    exact sweep_short z.pos _ _ _
  have d := norm_sub_le_norm_sub_add_norm_sub (B (B w)) (B w) w
  refine (norm_sub_le_norm_sub_add_norm_sub _ (direct U i w) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  change ‖B w-w‖ ≤ _ at b₀
  have g₀ : ‖direct U i w-w‖ ≤ 2*(G*h) := e i
  linarith only [b₀,c,d,g₀,mul_le_mul_of_nonneg_left z.high hg,
    mul_le_mul_of_nonneg_left (z.h_le hh) hg]

#print axioms LinkCap.constant

end YMCS.Peak.Lattice
