import LevelSpreadBudget
/-!
# The shared chart supplies the energy and mismatch bounds in the joint phase criterion
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
open YMCS.Level.Noise YMCS.Ward.Path
variable {P : Plan l 1} {β δ s h t w r u₀ σ α K ρ : ℝ} {A : Field (fine l M) → ℝ}
  {W : Comparison.Window l M} {E : Branch l M β 1 A}
  {g : Frames M} {Z : Field (fine l M)} {d : ℕ}
open YMCS.Contour
variable {I : Laws (fine l M)} {f : Frames (fine l M)} {G : Field (fine l M) → ℝ}
  {k : ℕ} {R J τ η θ κ D : ℝ} {p₀ : PhaseConstants}
theorem to_lift (frames : SharedFrame W (β/l.val) s ρ)
    (inv : Slice.Admitted I.a) (ph : ChartPhase I ρ G)
    (osc : Osc G (2*ρ) (K*k) b)
    (free : Test W I G ρ s (β/l.val) (Joint.radius β τ k))
    (coeff : Rates l K τ p₀.κ) (paid : p₀.A = 1+D) (small : β*b ≤ 1)
    (hr : 0 < ρ) (hb : 0 < β) (hp : 0 < τ) (hk : 0 < k) (hc : 0 ≤ K) :
    Joint.HasLift p₀ k D τ W I s (β/l.val) β := by
  intro V hv
  obtain ⟨f,hf⟩ := frames V hv
  refine ⟨centered ρ G f V,lifted ph inv hf,measured ph _ _,?_,?_⟩
  · intro z hz
    rw [tilt_center]
    exact mul_ne_zero (free V hv f hf z hz) (Complex.exp_ne_zero _)
  intro U hu
  have bound := phase_cost osc hr (by positivity) (f:=f) (hf U hu) V
  have pt : 0 ≤ 2*Joint.radius β τ k := by unfold Joint.radius; positivity
  refine (mul_le_mul_of_nonneg_left bound pt).trans ?_
  rw [Joint.allowance,paid,add_sub_cancel_right,one_mul,energyWeight]
  exact funding coeff hp hk hc hb small (energy_nonneg U)
    (sum_nonneg fun _ _ => Forest.db _) (Forest.count_pos _).le

#print axioms to_lift

end Spread

end YMCS.Level.PureGuard
