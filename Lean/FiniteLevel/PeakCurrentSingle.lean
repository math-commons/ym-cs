import PeakCurrentComparison
/-!
# The work of a one-link test has just one summand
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

theorem work_single (paths : Axis → List (Tap Axis)) (U : Field M)
    (x : Site M) (i : Axis) (a : ℝ) (u : Colour.Triple) :
    work paths U (singleLink U x i a u) =
      -⟪current U 1 (fieldResponse paths U) i x,sine (arc u a)⟫ := by
  let V := singleLink U x i a u
  have off (y : Site M) (j : Axis) (e : (y,j) ≠ (x,i)) : spin U V j y = 0 :=
    spin_off (if_neg e)
  have eq : spin U V i x = sine (arc u a) := by
    simp [V,spin,changeLink,singleLink]
  unfold work
  rw [sum_eq_single i]
  · rw [sum_eq_single x]
    · rw [eq]
    · intro y _ ne
      rw [off _ _ (by simp [ne]),inner_zero_right]
    · simp
  · intro j _ ne
    exact sum_eq_zero fun y _ => by rw [off _ _ (by simp [ne]),inner_zero_right]
  · simp

theorem sine_arc_error (p : ‖u‖ ≤ 1) (ha : 0 ≤ a) :
    ‖sine (arc u a) - a • u‖ ≤ a^3 := by
  rw [← lie_isometry,lie_sub,Colour.times,← project_sine]
  exact arc_skew p (abs_of_nonneg ha).le

lemma single_agrees (U : Field M) (x : Site M) (i : Axis) (a : ℝ) (u : Colour.Triple) :
    Agrees {x} U (singleLink U x i a u) := by
  intro y hy j
  exact if_neg (fun e => hy (mem_singleton.mpr (congrArg Prod.fst e)))

#print axioms work_single
#print axioms sine_arc_error
#print axioms single_agrees

end YMCS.Peak.Lattice
