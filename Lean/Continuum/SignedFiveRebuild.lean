import SignedFiveLayers
/-! Recover a linear bound for the heat eigenvalues from bounds on their projections. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

omit [DecidableEq I] in
lemma levels_price (x : I → ℝ) (p : ∀ i, 0 ≤ x i)
    (H : (I → ℝ) → ℂ) (C : (I → ℝ) → ℝ)
    (e : ‖H 0‖ ≤ C 0)
    (w : ∀ (u v : I → ℝ) (a : ℝ), 0 ≤ a → ‖H u‖ ≤ C u → ‖H v‖ ≤ C v →
      ‖H (a • u + v)‖ ≤ C (a • u + v))
    (b : ∀ t, ‖H (upperMask x t)‖ ≤ C (upperMask x t)) :
    ‖H x‖ ≤ C x := by
  have step (a : ℝ) (m : ℕ) (q : (univ.filter (fun i => a < x i)).card ≤ m) :
      ‖H (aboveFloor x a)‖ ≤ C (aboveFloor x a) := by
    induction m using Nat.strong_induction_on generalizing a with
    | h m ih =>
      by_cases t : (univ.filter (fun i => a < x i)).Nonempty
      · obtain ⟨y,h,l,r⟩ := levels_step x a t
        rw [r]
        exact w _ _ _ (sub_nonneg.mpr h.le) (b a)
          (ih _ (l.trans_le q) y le_rfl)
      have z : aboveFloor x a = 0 := by
        funext i
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun g =>
          t ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩))
      rwa [z]
  have z : aboveFloor x 0 = x := by
    funext i
    simp only [aboveFloor,sub_zero,max_eq_left (p i)]
  simpa only [z] using step 0 _ le_rfl

end YMCS.Marked.Shell.LocalPhase
end
