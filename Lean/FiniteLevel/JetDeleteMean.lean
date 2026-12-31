import JetDeletion
/-!
# Sensitivity of the inherited correction to small letters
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

variable {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) {v w : α → ℂ}
  (hit : Support V j tag) {η : ℝ}

include row hit in
theorem delete_mean_degree (h : Change v w (fun _ => 0) 0 η) (i : Fin n) (N : ℕ) :
    ‖shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i v) N -
      shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i w) N‖ ≤
      η * (coefficient N / P.δ * P.t)^N := by
  obtain ⟨hv,hw⟩ := RootError.disk h le_rfl (fun _ => le_rfl)
  have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
  refine delete_shell V P s row hx
    (LinearTag.first V (twice P s) j tag v volume triple_dim row
      (still_open _ s) hit hv i).summable
    (LinearTag.first V (twice P s) j tag w volume triple_dim row
      (still_open _ s) hit hw i).summable h.nn ?_ N
  intro m
  rw [WilsonLoop.Marked.High.jet_eq V P s volume triple_dim row hx]
  simp only [LinearTag.one]
  split
  · rw [LinearTag.value,LinearTag.value,← sub_mul,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases e : power v m = power w m
    · simpa only [e,sub_self,norm_zero] using h.nn
    simpa using RootError.product h m e
  rw [sub_zero,norm_zero]
  exact mul_nonneg h.nn (norm_nonneg _)

include row hit in
theorem delete_mean (h : Change v w (fun _ => 0) 0 η)
    (q : Response.Quiet V tag v) (qw : Response.Quiet V tag w) (i : Fin n) :
    ‖Response.meanResponse V P tag v s i - Response.meanResponse V P tag w s i‖ ≤
      η * (coefficient 4 / P.δ * P.t)^4 := by
  obtain ⟨hv,hw⟩ := RootError.disk h le_rfl (fun _ => le_rfl)
  rw [← Response.inherited_four V P tag v s row hv j hit q,
      ← Response.inherited_four V P tag w s row hw j hit qw]
  exact delete_mean_degree V P s row j tag hit h i 4

#print axioms delete_mean
end YMCS.Curvature.Jet
end
