import TangentProfile
/-! Expand all nonroot slots at once in the basis of the incoming
chart. The gauge can depend on the fixed root. -/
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
variable {I J : Type} {R : ℝ}

lemma expand_slots (e : AngleSlot N) (x : Fin p → Vars N) :
    iteratedFDeriv ℝ (p+1) (value β F) 0 (Fin.cons (unit e) x) =
      ∑ v, coeff p β F e v * ∏ i, x i (v i) := by
  let L := (iteratedFDeriv ℝ (p+1) (value β F) 0).curryLeft (unit e)
  have h := L.map_sum (α := fun _ => AngleSlot N) (fun i j => x i j • unit j)
  simp only [split_inputs] at h
  refine h.trans (sum_congr rfl fun v _ => ?_)
  rw [L.map_smul_univ (fun i => x i (v i)) (fun i => unit (v i)),smul_eq_mul,mul_comm]
  have g : (Fin.cons (unit e) (fun i => unit (v i)) : Fin (p+1) → Vars N) =
      fun i => unit (prepend e v i) := by
    funext i
    cases i using Fin.cases <;> simp [prepend]
  rw [RootGauge.coeff,Mixed.derivative,← g]
  rfl

namespace SmoothedStep
variable (y : SmoothedStep l τ r R)

lemma expand_two (o : AngleSlot (fine l y.s.M)) (v : ListOf y.s.M 2) :
    ∑ x, coeff 2 y.s.β y.s.F o x * sheet y.S o x v =
      D₃ y.s.incoming 0 (unit o) (y.rooted o (v 0)) (y.rooted o (v 1)) := by
  have a := expand_slots (β := y.s.β) (F := y.s.F) o (fun i => y.rooted o (v i))
  simp only [iteratedFDeriv_succ_apply_right] at a
  exact a.symm

lemma expand_three (o : AngleSlot (fine l y.s.M)) (v : ListOf y.s.M 3) :
    ∑ x, coeff 3 y.s.β y.s.F o x * sheet y.S o x v =
      D₄ y.s.incoming 0 (unit o) (y.rooted o (v 0)) (y.rooted o (v 1)) (y.rooted o (v 2)) := by
  have a := expand_slots (β := y.s.β) (F := y.s.F) o (fun i => y.rooted o (v i))
  simp only [iteratedFDeriv_succ_apply_right] at a
  exact a.symm

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
