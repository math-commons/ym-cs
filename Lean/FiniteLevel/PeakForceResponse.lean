import PeakForceLink
/-!
# The link response controlled by a backward covariant curl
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

def current (U : Field M) (h : ℝ) (F : Axis → Uniform M) (i : Axis) (x : Site M) :=
  Shift.curl h (backwards (direct U)) F (i+1) (i+2) x

def Response (o : Site M) (h L J : ℝ) (U : Field M)
    (F : Axis → Uniform M) (A₀ : Field M → ℝ) :=
  ∀ x, radius h o x ≤ L → ∀ i u, ‖u‖ ≤ 1 →
    A₀ (singleLink U x i (h^4) u) - A₀ U ≤ -h^7*⟪current U h F i x,u⟫ + J*h^8

lemma unit_test (v : Colour.Triple) : ∃ u, ‖u‖ ≤ 1 ∧ ⟪v,u⟫ = ‖v‖ := by
  by_cases z : v = 0
  · exact ⟨0,by simp,by simp [z]⟩
  have p := norm_pos_iff.mpr z
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
      inv_mul_cancel₀ p.ne']
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

theorem Response.current_bound (z : Response o h L J U F A₀)
    (cap : Cap U h) (link : LinkCap U h b)
    (hh : 0 < h) (sm : h ≤ 1/2) (stable : Holds o h L (b+2) 5 U A₀)
    (x : Site M) (hx : radius h o x ≤ L) (i : Axis) :
    ‖current U h F i x‖ ≤ (1+J)*h := by
  obtain ⟨u,p,e⟩ := unit_test (current U h F i x)
  have d := z x hx i u p
  rw [e] at d
  apply le_of_mul_le_mul_left _ (pow_pos hh 7)
  linarith only [d,stable _ (singleLink_edit cap link hh sm hx p i)]

#print axioms unit_test
#print axioms Response.current_bound

end YMCS.Peak.Lattice
