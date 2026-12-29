import PeakWorkQuadratic
/-!
# Cyclic face indexing agrees with the full curl energy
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

lemma cyclic_sum (T : Axis → Axis → ℝ) (s : ∀ i j, T i j = T j i)
    (z : ∀ i, T i i = 0) : ∑ i, ∑ j, T i j = 2 * ∑ i, T (i+1) (i+2) := by
  simp only [Fin.sum_univ_three,z]
  change 0 + T 0 1 + T 0 2 + (T 1 0 + 0 + T 1 2) + (T 2 0 + T 2 1 + 0) =
    2*(T 1 2 + T 2 0 + T 0 1)
  rw [s 1 0,s 0 2,s 2 1]
  ring

lemma curl_reverse (U : Field M) (h : ℝ) (V : Axis → Sections M) (i j : Axis) :
    Shift.curl h (transport U) V i j = -Shift.curl h (transport U) V j i := by
  rw [Shift.curl,Shift.curl,neg_sub]

lemma pair_norm_sq (h : ℝ) (w : Uniform M) : pair h w w = whole h w^2 :=
  real_inner_self_eq_norm_sq _

theorem linear_energy (hh : 0 < h) (U : Field M) (V : Axis → Sections M) :
    pairing h (linearFace U h V) (linearFace U h V) =
      h^3*exterior h (transport U) V := by
  have e := cyclic_sum (fun i j => ‖Shift.curl h (transport U) V i j‖^2)
    (fun i j => by rw [curl_reverse U h V i j,norm_neg])
    (fun i => by simp [Shift.curl])
  rw [exterior,e,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sum,pairing]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_norm_sq,whole_sq hh,PiLp.norm_sq_eq_of_L2]
  rfl

#print axioms cyclic_sum
#print axioms linear_energy

end YMCS.Peak.Lattice
