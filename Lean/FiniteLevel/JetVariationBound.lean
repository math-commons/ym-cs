import JetDifference
/-!
# A separated estimate for the covariance of the two changes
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

variable (j : Fin 2 ↪ ι) (tag : α → Option (Fin 2)) {v w : α → ℂ}
  (hit : Support V j tag)
variable {Y : Type} [DecidableEq Y] [PseudoMetricSpace Y]
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {ρ η : ℝ}
  (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ x ∈ V.S a, p x ∈ L a)
  (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
  (h : Change v w D ρ η) (hr : 0 ≤ ρ)


include row hit nn inc diam h hr

theorem variation_bound (q : Response.Quiet V tag v) :
    ‖covariance (gaussian ι P)
      (quadField V P tag (variation v w η) s 0) (quadField V P tag (variation v w η) s 1)‖ ≤
      Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (coefficient 4 / P.δ * P.t)^4 := by
  let b := variation v w η
  have d := variation_disk h nn hr
  have c := actual_pair V P j tag b s volume triple_dim row d hit
  have rate : ∀ a, ‖b a‖ * Real.exp ((0+ρ) * D a) ≤ 1 := by
    simpa only [zero_add,b] using variation_price h
  have t := priced V P j tag b s volume triple_dim row hit nn inc diam rate le_rfl hr
  have u : Summable (fun _ : α →₀ ℕ => (0:ℂ)) := summable_zero
  have k := delete_shell V P s row (mark_mem j) c.summable u
    (Real.exp_pos (-(ρ*dist (p (j 1)) (p (j 0))))).le
    (fun m => by simpa only [sub_zero,zero_mul,Real.exp_zero,mul_one] using t m) 4
  have z : shell (highOrder V) (fun _ => 0) 4 = 0 := by simp [shell]
  rw [z,sub_zero,gaussian_pair V P b s row d j tag hit (quiet_variation V tag h q)] at k
  exact k

#print axioms variation_bound
end YMCS.Curvature.Jet
end
