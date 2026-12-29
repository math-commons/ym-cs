import TreeStationarity

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

variable (r : Tower (fine l M) β C A) (o : Schur.Orbit τ (fine l M) β C)
    (ht : 0 < τ) (ha : Regular A)

include r o ht ha

theorem regular_output : Regular B.output := by
  have h := (stationary_branch B r o ht ha).1
  have a : ContDiffAt ℝ ω (testCost l M β τ A) (0,selected B 0) := by
    rw [selected_zero]
    exact regular_test ha
  exact (a.comp (f := fun v => (v,selected B v)) 0
    (contDiffAt_id.prodMk h)).congr_of_eventuallyEq ((selected_value B).mono fun _ e => e.symm)

theorem analytic_center : FieldAt (fun a : Space M => B.center (lift a)) 0 := by
  have h := (stationary_branch B r o ht ha).1
  have k := at_lift ((regular_fill _).comp 0 h)
  intro e i j
  refine (k e i j).congr_of_eventuallyEq ?_
  filter_upwards [selected_point B] with a he
  exact congrArg (fun U => (U e).val i j) he.symm

theorem strict_test : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
    B.output (lift p.1) ≤ testCost l M β τ A p ∧
    (testCost l M β τ A p ≤ B.output (lift p.1) → selected B p.1 = p.2) := by
  filter_upwards [joint_test B,tie_stationary B,(stationary_branch B r o ht ha).2]
    with p h k s
  exact ⟨h,fun e => s.mp (k e)⟩

/-- A neighborhood of the pair of compact fields. In particular
an arbitrary competitor tying the value there is the chosen center. -/
theorem strict_pair : ∀ᶠ p in 𝓝 ((1:Field M),(1:Field (fine l M))),
    OnTree l M p.2 → B.output p.1 ≤ charge l M β τ A p.1 p.2 ∧
      (charge l M β τ A p.1 p.2 ≤ B.output p.1 → p.2 = B.center p.1) := by
  have a := cont_coord.comp (continuous_fst.tendsto ((1:Field M),(1:Field (fine l M))))
  have b := (rawCoord_tends (l := l) (M := M)).comp
    (continuous_snd.tendsto ((1:Field M),(1:Field (fine l M))))
  filter_upwards [(a.prodMk_nhds b).eventually (strict_test B r o ht ha),
    a.eventually (selected_point B),recover_near.prod_nhds raw_recover] with p h j k hT
  change B.output (lift (coord p.1)) ≤
      charge l M β τ A (lift (coord p.1)) (rawPoint (rawCoord l M p.2)) ∧
    (charge l M β τ A (lift (coord p.1)) (rawPoint (rawCoord l M p.2)) ≤
      B.output (lift (coord p.1)) → selected B (coord p.1) = rawCoord l M p.2) at h
  change rawPoint (selected B (coord p.1)) = B.center (lift (coord p.1)) at j
  rw [k.1,k.2 hT] at h
  rw [k.1] at j
  exact ⟨h.1,fun e => (k.2 hT).symm.trans ((congrArg rawPoint (h.2 e)).symm.trans j)⟩

end
end YMCS.Torus.Vacuum.Slice
