import PeakAngleWindow
/-!
# Forward and reverse transport in a rooted chart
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
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
lemma prior_at (U : Field M) (i : Axis) (v : Lattice.Uniform M) (x : Site M) :
    (direct U i).symm v x = (Colour.adjoint (U (prior x i,i))).symm (v (prior x i)) := rfl

lemma move_forward (g : SU) (u v : Colour.Triple) :
    ‖Colour.adjoint g u - v‖ ≤ ‖u-v‖ + 2*op.d g 1*‖u‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
    ((add_le_add (turn_small g u) le_rfl).trans_eq (add_comm _ _))

lemma move_back (g : SU) (u v : Colour.Triple) :
    ‖(Colour.adjoint g).symm u - v‖ ≤ ‖u-v‖ + 2*op.d g 1*‖u‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans ?_
  rw [add_comm _ ‖u-v‖,← (Colour.adjoint g).norm_map ((Colour.adjoint g).symm u - u),
    map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev u (Colour.adjoint g u)]
  exact add_le_add le_rfl (turn_small g u)

lemma Cap.at_site (a : Cap U r) (i : Axis) (p : List (Axis × Bool)) (x : Site M) :
    ‖along (direct U) p (raw U i) x‖ ≤ r^2 := by
  refine (norm_le_pi_norm _ _).trans ?_
  rw [along_norm]
  exact cap_dual U zero_lt_one (b:=r^2) (by simpa [Cap] using a) (sq_nonneg _) i

#print axioms move_forward
#print axioms move_back
#print axioms Cap.at_site

end YMCS.Peak.Lattice
