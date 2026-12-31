import ParityStateScale
/-!
# The Gaussian remainder after the first direct increment

The value at retained zero has been subtracted exactly once.
The remainder includes the three connected pairs transported by the phase.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales Bare
open YMCS.Conditioned
variable (S : LadderScheme l τ 1) (m : ℕ+) (j : ℕ) (hL : 0 < L)
variable {s : PairStep 1} {z x : ℝ}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching

abbrev ContinuationRoute (s : PairStep 1) :=
  Route s.M s.output (Schur.step s.l s.M s.τ (Schur.wilson (Cells.fine s.l s.M)))

theorem physical_solved (hg : 0 < g) (k : geometry (τ:=τ) m j hL g s) :
    Solved s.τ _ s.β (Schur.wilson _) s.A := by
  rw [k.2.2.1]
  exact Solved.start _ (by rw [k.2.1]; exact beta_pos hg (obs m j hL))

theorem route_exists (ht : 0 < τ) (hg : 0 < g) (k : geometry (τ:=τ) m j hL g s) :
    Nonempty (ContinuationRoute s) :=
  ⟨.finish (.advance (solved_history (physical_solved m j hL hg k)) (k.1.symm ▸ ht))⟩

def schurRest (s : PairStep 1) (W : AtStep s) (R : ContinuationRoute s) :=
  (s.β * (gap j:ℝ)^3)^2 *
    ((state s.q).advance (Route.condition s.B W)).response R.realLaw

theorem remainder_identity (ht : 0 < τ) (hg : 0 < g) (k : geometry (τ:=τ) m j hL g s)
    (W : AtStep s) (R : ContinuationRoute s) :
    distance L (fraction m) * wilson m j g = schurValue j s W + schurRest j s W R := by
  have old := physical_solved m j hL hg k
  have p : 0 < s.τ := by rw [k.1]; exact ht
  rw [state_mesh m j hL hg k.2.2.2.1 k.2.2.2.2.1 k.2.1 (.move s.B old p W R),
    Route.step_response,mul_add]
  rfl

theorem remainder_match (ht : 0 < τ) (hl : 32 ≤ l.val) (hg : 0 < g) {η : ℝ} (a : 0 < η) :
    ∀ᶠ j in atTop, onGrid S m j hL g →
      ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      geometry (τ:=τ) m j hL g s ∧
      ∃ v : FirstRows s, v.Shared ∧ ∃ W : AtStep s, W.op = (pairCore v).op ∧
      Nonempty (ContinuationRoute s) ∧ ∀ R : ContinuationRoute s,
        |interactingError m j g hL -
          (((clusterSample m j hL g).read.im - s.value.im) - schurRest j s W R) /
            distance L (fraction m)| < η := by
  have hd := (geom m hL).distance_pos
  have hz := run_pos m hL hg
  filter_upwards [first_schur S m hL (by omega) hg,
    (stepError_limit S m hl hz).eventually (gt_mem_nhds (mul_pos a hd))] with j h p y
  obtain ⟨s,u,k,v,c,W,e,b⟩ := h y
  refine ⟨s,u,k,v,c,W,e,route_exists m j hL ht hg k,fun R => ?_⟩
  rw [initial_value m j hL hg,interactingError,← mul_div_cancel_left₀
    (scaled m j g hL - wilson m j g) hd.ne',← sub_div,abs_div,abs_of_pos hd,div_lt_iff₀ hd,
    mul_sub,remainder_identity m j hL ht hg k W R]
  exact lt_of_eq_of_lt (congrArg abs (by ring)) (b.trans_lt p)

#print axioms route_exists
#print axioms remainder_identity
#print axioms remainder_match
end YMCS.Torus.ParityClover.Grid
end
