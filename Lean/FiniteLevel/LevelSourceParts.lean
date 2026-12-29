import LevelSourceLocal
/-!
# A small complex center is an admissible pair of real directions
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
def realDir (q : Vec ι) (i : ι) : Colour.Triple := WithLp.toLp 2 (fun j => (q i j).re)

def imagDir (q : Vec ι) (i : ι) : Colour.Triple := WithLp.toLp 2 (fun j => (q i j).im)

omit [Fintype ι] in
theorem split (q : Vec ι) : source (realDir q) (imagDir q) = q := by
  funext i j
  change ((q i j).re : ℂ) + Complex.I * (q i j).im = q i j
  rw [mul_comm,Complex.re_add_im]

lemma parts {x : Colour.Triple} (h : ∀ j, ‖x j‖ ≤ ‖q‖) : ‖x‖ ≤ 2*‖q‖ := by
  have a : ‖x‖^2 ≤ 3*‖q‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (sum_le_sum (g:=fun _ => ‖q‖^2) (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans_eq ?_
    simp [Axis]
  nlinarith [norm_nonneg q,norm_nonneg x]

theorem directions (q : Vec ι) (i : ι) : Cut.size (realDir q i) (imagDir q i) ≤ 4*‖q‖ := by
  have b (j : Axis) : ‖q i j‖ ≤ ‖q‖ := (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  rw [Cut.size]
  calc
    _ ≤ 2*‖q‖ + 2*‖q‖ := add_le_add
      (parts (q:=q) fun j => (Complex.abs_re_le_norm _).trans (b j))
      (parts (q:=q) fun j => (Complex.abs_im_le_norm _).trans (b j))
    _ = _ := by ring

#print axioms split
#print axioms directions

end Source

end YMCS.Level.PureGuard
