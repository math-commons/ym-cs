import PeakHodgeLink
/-!
# The linear and covariant kernel values differ by one power of mesh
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
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

theorem LinkCap.correction_error (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (size : ∀ i, ‖F i‖ ≤ 1) (p : List (Tap Axis)) :
    ‖correction (direct U) F p - correction (direct (blank M)) F p‖ ≤
      moment p * (2*(b*h)) := by
  induction p with
  | nil => simp [correction,Shift.moment]
  | cons a p ih =>
    have e := (f.path_error hh hb a.path (F a.input)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
        (by positivity : 0 ≤ 2*(b*h)) (size _)) (Nat.cast_nonneg _))
    simp only [correction,Shift.moment,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    rw [add_sub_add_comm,← smul_sub,sub_sub_sub_cancel_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

theorem Matched.close (p : Matched P paths K) (f : LinkCap U h b)
    (hh : 0 < h) (hb : 0 ≤ b) (size : ∀ i, ‖F i‖ ≤ 1) (i : Axis) :
    ‖liftKernel paths U F i - P F i‖ ≤ K*(2*(b*h)) := by
  rw [p.reads,liftKernel,liftKernel,add_sub_add_left_eq_sub]
  exact (f.correction_error hh hb size _).trans (mul_le_mul_of_nonneg_right
    ((moment_le _).trans (p.price i)) (by positivity))

#print axioms LinkCap.correction_error
#print axioms Matched.close

end YMCS.Peak.Lattice
