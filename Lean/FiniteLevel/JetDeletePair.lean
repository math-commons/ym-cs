import JetDeletion
/-!
# Dropping vertices while keeping the separation of the marks

The second mark still has to be reached in every selected word,
including those affected by the deletion.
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

theorem delete_term (m : α →₀ ℕ) :
    ‖selection V P j tag v s volume m - selection V P j tag w s volume m‖ ≤
    η * Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) *
      ‖jet V P s volume (active j {0,1}) (j 0) m‖ := by
  have pos := mul_nonneg h.nn (Real.exp_pos (-(ρ*dist (p (j 1)) (p (j 0))))).le
  simp only [selection,two]
  split
  · rename_i r
    rw [panel,panel,← sub_mul,norm_mul]
    by_cases z : coeff (boost V) (half P s) volume (active j {0,1}) (j 0) m = 0
    · simp only [jet,z,mul_zero,norm_zero,le_refl]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases u : power v m = power w m
    · rwa [u,sub_self,norm_zero]
    have k := killed tag v m r.2
    have ne : power v m ≠ power (dropSecond tag v) m := by
      rw [k]
      intro t
      apply u
      obtain ⟨a,ha,e⟩ : ∃ a ∈ m.support, v a ≠ w a := by
        by_contra! f
        apply u
        unfold power Finsupp.prod
        exact prod_congr rfl (fun a ha => by simp only [f a ha])
      rw [t]
      symm
      unfold power Finsupp.prod
      exact prod_eq_zero ha (by simp only [(h.drop a e).1,zero_pow (Finsupp.mem_support_iff.mp ha)])
    have g := bridge V j tag v hit nn inc diam
    obtain ⟨x,y⟩ := reach (boost V) (half P s) volume triple_dim (row_boost V P s row)
      (half_slack P s) (j 0) (mark_mem j) g m ne z
    have b : Change v w D (0+ρ) η := by simpa
    simpa using RootError.reserve b le_rfl hr m u x y
  rw [sub_zero,norm_zero]
  exact mul_nonneg pos (norm_nonneg _)

theorem delete_pair_degree (N : ℕ) :
    ‖shell (highOrder V) (selection V P j tag v s volume) N -
      shell (highOrder V) (selection V P j tag w s volume) N‖ ≤
      η * Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (coefficient N / P.δ * P.t)^N := by
  obtain ⟨hv,hw⟩ := RootError.disk h hr nn
  exact delete_shell V P s row (mark_mem j)
    (actual_pair V P j tag v s volume triple_dim row hv hit).summable
    (actual_pair V P j tag w s volume triple_dim row hw hit).summable
    (mul_nonneg h.nn (Real.exp_pos _).le)
    (delete_term V P s row j tag hit nn inc diam h hr) N

theorem delete_pair (q : Response.Quiet V tag v) (qw : Response.Quiet V tag w) :
    ‖Response.pairResponse V P tag v s 0 1 - Response.pairResponse V P tag w s 0 1‖ ≤
      η * Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (coefficient 6 / P.δ * P.t)^6 := by
  obtain ⟨hv,hw⟩ := RootError.disk h hr nn
  rw [← Response.direct_six V P v s row hv j tag hit q,
      ← Response.direct_six V P w s row hw j tag hit qw]
  exact delete_pair_degree V P s row j tag hit nn inc diam h hr 6

#print axioms delete_pair
end YMCS.Curvature.Jet
end
