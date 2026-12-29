import GaugePair
import GaugeTree
/-! Bounds on smoothed columns and on both site gauge potentials.
Only the fixed-block cost of the potentials enters this part. -/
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

structure SmoothedStep (l : ℕ+) (τ r R : ℝ) where
  s : SelectedStep l τ
  P : Potential l s.M
  S : EdgeRows l s.M
  rep : MatrixData.Representative s.B P S r (R/l.val)

namespace SmoothedStep
variable (y : SmoothedStep l τ r R)

abbrev mark (a : AngleSlot y.s.M) := rawMark l y.s.M a

def raw (a : AngleSlot y.s.M) : Vars (fine l y.s.M) := fun i => unrotated y.s.B i a

def smooth (a : AngleSlot y.s.M) : Vars (fine l y.s.M) := fun i => RootGauge.lin y.S i a

def rooted (e : AngleSlot (fine l y.s.M)) (a : AngleSlot y.s.M) :
    Vars (fine l y.s.M) := fun i => based y.S e i a

def gaugeOne (a : AngleSlot y.s.M) := fun x k => y.P x k a

def gaugeTwo (e : AngleSlot (fine l y.s.M)) (a : AngleSlot y.s.M) :=
  fun x k => correction y.S e x k a

lemma raw_eq (a : AngleSlot y.s.M) :
    y.smooth a - y.raw a = Infinitesimal.gradient (y.gaugeOne a) := by
  ext i
  have h := congrFun (MatrixData.components y.s.B y.P y.S y.rep i) a
  simp only [Pi.add_apply,Pi.sub_apply] at h
  simp only [Pi.sub_apply,smooth,RootGauge.lin,raw,Infinitesimal.gradient,gaugeOne,h]
  ring

lemma rooted_eq (e : AngleSlot (fine l y.s.M)) (a : AngleSlot y.s.M) :
    y.rooted e a - y.smooth a = Infinitesimal.gradient (y.gaugeTwo e a) := by
  ext i
  simp only [Pi.sub_apply,smooth,rooted,based_eq,Infinitesimal.gradient,gaugeTwo,Pi.add_apply]
  ring

lemma of_mass {x : Site (fine l M)} {v : Row M} {K : ℝ}
    (h : mass l r x v ≤ K) (a : AngleSlot M) :
    |v a| ≤ K * exp (-r * dist (scaledSite l x) (rawMark l M a)) := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact le_trans (single_le_sum (f := fun j => exp (r * dist (scaledSite l x)
    (rawMark l M j)) * |v j|) (fun j _ => by positivity) (mem_univ a)) h

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
