import PeakWorkCyclic
/-!
# The mixed face term has precisely the sine-test coefficient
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

lemma bracket_reverse (u v : Colour.Triple) : lieBracket u v = - lieBracket v u := by
  apply Colour.faithful
  rw [← neg_one_smul ℝ (lieBracket v u),Colour.times,neg_one_smul,bracket_lie,
    bracket_lie,neg_sub]

lemma bracket_self (u : Colour.Triple) : lieBracket u u = 0 := by
  apply Colour.faithful
  rw [bracket_lie,sub_self,show Colour.lie 0 = 0 from norm_eq_zero.mp
    (by rw [lie_isometry,norm_zero])]

theorem mixed_energy (hh : 0 < h) (U : Field M) (V : Axis → Sections M) :
    2*pairing h (dual U h) (squareFace V) = h^3*sineTerm U h V := by
  let T (i j : Axis) := ∑ x, (h⁻¹)^2 *
    ⟪sine (Torus.face U x i j),lieBracket (V i x) (V j x)⟫
  have sym (i j : Axis) : T i j = T j i := by
    refine sum_congr rfl fun x _ => ?_
    have flip : Torus.face U x i j = (Torus.face U x j i)⁻¹ := by
      unfold Torus.face
      group
    rw [flip,sine_inv,bracket_reverse (V i x) (V j x),inner_neg_left,inner_neg_right,neg_neg]
  have z (i : Axis) : T i i = 0 := by simp [T,bracket_self]
  change _ = h^3 * ∑ i, ∑ j, T i j
  rw [cyclic_sum T sym z,pairing_sum hh,mul_left_comm]
  simp only [T,dual,squareFace,real_inner_smul_left]

#print axioms bracket_reverse
#print axioms mixed_energy

end YMCS.Peak.Lattice
