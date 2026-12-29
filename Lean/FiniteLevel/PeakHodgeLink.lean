import PeakHodgeKernel
/-!
# Cost of replacing one covariant translation by a flat translation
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

theorem LinkCap.step_error (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (i : Axis) (w : Uniform M) :
    ‖direct U i w - direct (blank M) i w‖ ≤ 2*(b*h)*‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [Pi.sub_apply,direct_at,blank_at]
  exact (turn_small (U (x,i)) (w (Torus.step x i))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (f x i) (by norm_num))
      (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity))

theorem LinkCap.back_error (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (i : Axis) (w : Uniform M) :
    ‖(direct U i).symm w - (direct (blank M) i).symm w‖ ≤ 2*(b*h)*‖w‖ := by
  have a := f.step_error hh hb i ((direct (blank M) i).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] at a
  rw [← (direct U i).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact a

theorem LinkCap.path_error (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (p : List (Axis × Bool)) (w : Uniform M) :
    ‖along (direct U) p w - along (direct (blank M)) p w‖ ≤
      p.length*(2*(b*h)*‖w‖) := by
  induction p with
  | nil => simp [along]
  | cons a p ih =>
    obtain ⟨i,d⟩ := a
    let z := along (direct (blank M)) p w
    have e : ‖z‖ = ‖w‖ := along_norm _ _ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    cases d
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (direct U i z) _).trans ?_
      change ‖direct U i (along _ p w) - direct U i z‖ + ‖direct U i z -
        direct (blank M) i z‖ ≤ _
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact add_le_add ih ((f.step_error hh hb i z).trans_eq (by rw [e]))
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((direct U i).symm z) _).trans ?_
    change ‖(direct U i).symm (along _ p w) - (direct U i).symm z‖ +
      ‖(direct U i).symm z - (direct (blank M) i).symm z‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih ((f.back_error hh hb i z).trans_eq (by rw [e]))

#print axioms LinkCap.back_error
#print axioms LinkCap.path_error

end YMCS.Peak.Lattice
