import PeakClearFade
/-!
# Two Lipschitz masks and exact readback on constant regions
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

def curtain (o : Site M) (h R : ℝ) (x : Site M) := ramp 1 (radius h o x - R + 1)

theorem curtain_masks (o : Site M) (hh : 0 < h) (R : ℝ) :
    Mask h (curtain o h R) ∧ Mask h (fun x => 1 - curtain o h R x) := by
  have d (x : Site M) (i : Axis) :
      |curtain o h R (Torus.step x i)-curtain o h R x| ≤ h := by
    unfold curtain
    refine (ramp_lip zero_lt_one (h:=h) ?_).trans (div_one _).le
    rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact (radius_radial hh o).step x i
  refine ⟨⟨fun _ => ramp_small ..,d⟩,⟨?_,?_⟩⟩
  · intro x
    have a : 0 ≤ curtain o h R x := le_max_left _ _
    have b₁ : curtain o h R x ≤ 1 := (le_abs_self _).trans (ramp_small ..)
    rw [abs_of_nonneg (sub_nonneg.mpr b₁)]
    linarith
  intro x i
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact d x i

lemma curtain_one (p : radius h o x ≤ R) : curtain o h R x = 1 :=
  ramp_one zero_lt_one (by linarith)
lemma curtain_zero (p : R+1 ≤ radius h o x) : curtain o h R x = 0 :=
  ramp_zero zero_lt_one (by linarith)

lemma same_dual (a : ∀ i, W (x,i) = U (x,i))
    (b₀ : ∀ j i, W (Torus.step x j,i) = U (Torus.step x j,i))
    (h : ℝ) (i : Axis) : dual W h i x = dual U h i x := by
  simp only [dual,Torus.face,a,b₀]

lemma vacuum_dual (h : ℝ) (x : Site M) (i : Axis) :
    dual (1 : Field M) h i x = 0 := by
  have p : sine 1 = 0 := by
    rw [← norm_eq_zero,← lie_isometry,← project_sine,show (1:SU).val = 1 from rfl,
      sub_self,map_zero,norm_zero]
  simp [dual,Torus.face,p]

#print axioms curtain_masks
#print axioms same_dual
#print axioms vacuum_dual

end YMCS.Peak.Lattice
