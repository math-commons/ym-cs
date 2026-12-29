import PeakTestPositive
/-!
# The Wilson defect and the exact norm of its cyclic sine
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

theorem bare_square (g : SU) : ‖sine g‖^2 = 2*defect g - (defect g)^2 := by
  have t := Vacuum.square g
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three]
  simp only [sine,unpack,WithLp.ofLp_toLp,Real.inner_apply,defect,Matrix.trace_fin_two,
    (quaternion g).1,Complex.add_re,Complex.conj_re,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im] at t ⊢
  norm_num [color,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
    Matrix.smul_apply,Complex.real_smul]
  linarith only [t]

lemma defect_distance (g : SU) : op.d g 1 ^ 2 = 2*defect g := wilson_norm g

#print axioms bare_square
#print axioms defect_distance

end YMCS.Peak.Lattice
