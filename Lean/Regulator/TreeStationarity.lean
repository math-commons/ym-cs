import FreeHessian

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

def selected (a : Space M) : Space2 l M := rawCoord l M (B.center (lift a))

lemma selected_zero : selected B 0 = 0 := by
  rw [selected,lift_zero,center_one,raw_coord_one]

lemma lifting : Tendsto (lift (M := M)) (𝓝 0) (𝓝 1) := by
  simpa only [lift_zero] using (cont_lift.tendsto (0:Space M))

lemma selected_limit : Tendsto (selected B) (𝓝 0) (𝓝 0) :=
  rawCoord_tends.comp ((center_tends B).comp lifting)

lemma selected_point :
    ∀ᶠ a in 𝓝 (0:Space M), rawPoint (selected B a) = B.center (lift a) := by
  filter_upwards [lifting.eventually (center_tree B),
    ((center_tends B).comp lifting).eventually raw_recover] with a ht hr using hr ht

lemma selected_value :
    ∀ᶠ a in 𝓝 (0:Space M), testCost l M β τ A (a,selected B a) = B.output (lift a) := by
  filter_upwards [selected_point B] with a ha
  simp only [testCost,ha,Branch.output]

lemma competitors : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
    ∀ᶠ v in 𝓝 p.2, B.output (lift p.1) ≤ testCost l M β τ A (p.1,v) := by
  filter_upwards [(joint_test B).eventually_nhds] with p hp
  exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually hp

lemma tie_stationary : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
    testCost l M β τ A p ≤ B.output (lift p.1) → score (testCost l M β τ A) p = 0 := by
  filter_upwards [competitors B] with p h e
  have k : IsLocalMin (fun v => testCost l M β τ A (p.1,v)) p.2 :=
    h.mono fun _ a => e.trans a
  exact k.fderiv_eq_zero

lemma selected_stationary :
    ∀ᶠ a in 𝓝 (0:Space M), score (testCost l M β τ A) (a, selected B a) = 0 := by
  have t := (tendsto_id (x := 𝓝 (0:Space M))).prodMk_nhds (selected_limit B)
  filter_upwards [t.eventually (tie_stationary B),selected_value B] with a h e
  exact h e.le

theorem stationary_branch (r : Tower (fine l M) β C A)
    (o : Schur.Orbit τ (fine l M) β C) (ht : 0 < τ) (ha : Regular A) :
    ContDiffAt ℝ ω (selected B) 0 ∧
    ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
      score (testCost l M β τ A) p = 0 ↔ selected B p.1 = p.2 := by
  have z := (selected_stationary B).self_of_nhds
  rw [selected_zero] at z
  obtain ⟨g,_,hg,u,_⟩ := unique_score (regular_test ha) z (lower_test r o ht)
  have t := (tendsto_id (x := 𝓝 (0:Space M))).prodMk_nhds (selected_limit B)
  have e : selected B =ᶠ[𝓝 0] g := by
    filter_upwards [t.eventually u, selected_stationary B] with a hu h
    exact (hu.mp h).symm
  refine ⟨hg.congr_of_eventuallyEq e,?_⟩
  filter_upwards [u,(continuous_fst.tendsto (0:Space M × Space2 l M)).eventually e] with p h w
  rw [h,w]

end
end YMCS.Torus.Vacuum.Slice
