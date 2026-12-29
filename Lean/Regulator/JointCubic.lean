import EnergySlots
import MismatchCubic
import IncomingKernel
/-! The cubic of the full joint energy on localized directions. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} (s : I → SelectedStep l τ)
    {U V W Z : ∀ i, Set (Scaled l (s i).M)}
    {u v w z : ∀ i, JointPoint l (s i).M}
    {Q : ∀ i, Site (fine l (s i).M) → Axis → ℝ}
    {f g h t : ∀ i, Vars (fine l (s i).M)}

theorem joint_three (p : AllStages l τ 3) (a : InChart U u) (b : InChart V v) (c : InChart W w) :
    Tight (fun i => U i ∪ (V i ∪ W i))
      (fun i => D₃ (s i).jointEnergy 0 (u i) (v i) (w i)) := by
  have x := (incoming_three s p a.onFine b.onFine c.onFine).scale l.val
  have y := (mismatch_three a b c).scale τ⁻¹
  exact (x.add y).by_eq (fun i => split_three (s i) (u i) (v i) (w i))

def highPulse (i : Slot l M) : JointPoint l M := (0,Slice.pulse i.1 i.2)

theorem high_chart (v : ∀ i, Slot l (s i).M) :
    InChart (fun i => {loc (v i)}) (fun i => highPulse (v i)) := by
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J k e
  refine ⟨1,1,zero_lt_one,zero_le_one,fun j => ?_⟩
  dsimp only
  rw [diam_pair,highPulse,high_code,Pi.single_apply]
  split
  · rename_i h
    rw [h,show marks l (s (k j)).M (.inl (v (k j))) = loc (v (k j)) from rfl,
      dist_self,mul_zero,exp_zero,one_mul,abs_one]
  · rw [abs_zero]
    positivity

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
