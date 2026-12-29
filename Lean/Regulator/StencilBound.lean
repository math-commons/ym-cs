import StencilCount
import StencilJet
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

variable [Fintype I] [Fintype J]

/-- No injectivity requirement on either list of offsets. In a
periodic box each term is counted as often as in the lifted stencil. -/
theorem local_to_global (U : Field M) (F : Field (fine k M))
    (v : I → Site (fine k M)) (i : I → Axis) (w : J → Site M) (j : J → Axis)
    {R : Site M → ℝ} {D : ℝ} (p : 0 ≤ D)
    (h : ∀ x, |R x| ≤ D*(patch (faces F) (start k) v i x +
      patch (mismatch U F) id w j x)) :
    L R ≤ D * ((Fintype.card I:ℝ)+Fintype.card J) *
      (√(energy F)+√(links (mismatch U F))) := by
  let a := patch (faces F) (start k) v i
  let b := patch (mismatch U F) id w j
  have q : L R ≤ L (D • (a+b)) := L_mono h
  rw [L_smul _ p] at q
  have e := (triangle a b).trans (add_le_add
    (patch_L (faces F) (start k) (Schur.Estimate.source_inj k M) v i)
    (patch_L (mismatch U F) id Function.injective_id w j))
  rw [face_energy] at e
  refine (q.trans (mul_le_mul_of_nonneg_left e p)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [add_mul,mul_add,mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))) p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A concrete representation to be checked inside the lifted box.
x is the original input, y its local flat replacement. The scale a
bounds both. D is a geometric cost for local transport. -/
def Replacement (I J : Type) [Fintype I] [Fintype J]
    (U : Field M) (F : Field (fine k M)) (f : Axis → Axis → E → ℝ) (D a : ℝ) :=
  ∀ i c : Axis, ∃ (v : I → Site (fine k M)) (ι : I → Axis)
    (w : J → Site M) (j : J → Axis),
    ∀ o : Site M, ∃ x y : E, ‖x‖ ≤ a ∧ ‖y‖ ≤ a ∧ f i c y = 0 ∧
      f i c x = residual U F i c o ∧
      ‖x-y‖ ≤ D*(patch (faces F) (start k) v ι o + patch (mismatch U F) id w j o)

end
end YMCS.Torus.Squares
