import JetKernelBudget
import JetDeleteMean
/-!
# Order-four budget for the isolated quadratic phase of an inherited insertion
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


variable {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) {v : α → ℂ}
  (hit : Support V j tag)

open Response
include row hit
theorem one_kernel_prices (hv : ∀ x, ‖v x‖ ≤ 1) (q : Quiet V tag v) (i : Fin n) :
    let w := Response.keep V tag v
    let price := (coefficient 4 / P.δ * P.t)^4
    ‖meanResponse V P tag w s i‖ ≤ price ∧
    ‖meanResponse V P tag v s i - meanResponse V P tag w s i‖ ≤ price := by
  let w := Response.keep V tag v
  have r (a) : ‖w a‖ ≤ 1 := by
    unfold w Response.keep
    split
    · exact hv a
    simp
  have a : Change v w (fun _ => 0) 0 1 := by
    refine ⟨zero_le_one,by simpa using hv,fun x ne => ⟨?_,by simpa using hv x⟩⟩
    unfold w Response.keep at ne ⊢
    split
    · exact (ne (if_pos (by assumption)).symm).elim
    rfl
  have b : Change w 0 (fun _ => 0) 0 1 :=
    ⟨zero_le_one,by simpa using r,fun x _ => ⟨rfl,by simpa using r x⟩⟩
  have z : meanResponse V P tag 0 s i = 0 := by
    have k : quadField V P tag 0 s i = 0 := by
      rw [← Y_two]
      funext X
      simp [Response.Y,Response.part,item]
    simp [meanResponse,firstTwo,Response.Y,Response.part,item,k,base]
  have d := delete_mean V P s row j tag hit b (keep_quiet V tag v)
    (fun _ _ _ => Or.inl rfl) i
  have e := delete_mean V P s row j tag hit a q (keep_quiet V tag v) i
  rw [z,sub_zero,one_mul] at d
  rw [one_mul] at e
  exact ⟨d,e⟩

#print axioms one_kernel_prices
end YMCS.Curvature.Jet
end
