import JetSixth
/-!
# A marked coefficient after dropping small vertices

Apply the whole-word bound to a difference. The size of the deleted
letters is paid only once, regardless of their multiplicity.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open Torus Torus.Vacuum Torus.Vacuum.Slice
open LocalRoot RootError
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (s : Spare P) (row : Row V (twice P s))

variable {B : Finset ι} {x : ι} (hx : x ∈ B)
    {f g : (α →₀ ℕ) → ℂ} {η : ℝ}

include hx row in
theorem delete_shell (hf : Summable f) (hg : Summable g) (hη : 0 ≤ η)
    (cost : ∀ m, ‖f m - g m‖ ≤ η * ‖jet V P s volume B x m‖) (N : ℕ) :
    ‖shell (highOrder V) f N - shell (highOrder V) g N‖ ≤
      η * (coefficient N / P.δ * P.t)^N := by
  let d := highOrder V
  let y := fun m => ‖jet V P s volume B x m‖
  have cut (a : (α →₀ ℕ) → ℂ) (ha : Summable a) :
      Summable (fun m => if d m = N then a m else 0) := by
    refine Summable.of_norm_bounded ha.norm fun m => ?_
    split <;> simp
  have c : Summable (fun m => if N ≤ d m then y m else 0) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      (basic_cost V P s volume triple_dim row hx).1
    · split <;> first | exact norm_nonneg _ | exact le_rfl
    · split <;> first | exact le_rfl | exact norm_nonneg _
  rw [shell,shell,← (cut f hf).tsum_sub (cut g hg)]
  have hh := (cut f hf).sub (cut g hg)
  refine (norm_tsum_le_tsum_norm hh.norm).trans ((hh.norm.tsum_le_tsum ?_ (c.mul_left η)).trans ?_)
  · intro m
    split_ifs with h t
    · exact cost m
    · exact False.elim (t h.ge)
    · simp only [sub_zero,norm_zero]
      exact mul_nonneg hη (norm_nonneg _)
    simp
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ((polynomial_tail V P s volume triple_dim row hx N).trans ?_) hη
  exact pow_le_pow_left₀ (mul_pos (radiusCost_pos P N) P.tp).le
    (mul_le_mul_of_nonneg_right (fixed_width P s N) P.tp.le) _

#print axioms delete_shell
end YMCS.Curvature.Jet
end
