import LevelStationTotal
import LevelStationSweep
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Holomorphic displaced density through the entire deformation
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
def energy (Y : ι → Cut.Space) := ∑ i, Cut.quad (Y i)

def mass (Y : ι → Cut.Space) := ∑ a, T.f a Y

def exponent (q : ι → Cut.Space) (c : ℂ) (Y : ι → Cut.Space) :=
  c + energy q - energy (Y-q) + mass T (Y-q)

def density (q : ι → Cut.Space) (c : ℂ) (Y : ι → Cut.Space) :=
  Complex.exp (exponent T q c Y)

theorem regular (Y : ι → Cut.Space) : AnalyticAt ℂ energy Y := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have a : AnalyticAt ℂ (fun Z : ι → Cut.Space => Z i) Y :=
    (ContinuousLinearMap.proj i : (ι → Cut.Space) →L[ℂ] Cut.Space).analyticAt _
  exact (Cut.entire _).comp a

include s in
theorem analytic (hr : 0 < r) (c : ℂ) (Y : ι → Cut.Space)
    (hy : Y ∈ Bend.sweep (path u v hr) (Metric.closedBall 0 r)) :
    AnalyticAt ℂ (density T (source u v) c) Y := by
  have d : AnalyticAt ℂ (fun X => X - source u v) Y := analyticAt_id.sub analyticAt_const
  have m : AnalyticAt ℂ (mass T) (Y-source u v) :=
    Finset.analyticAt_fun_sum _ fun a _ => T.reg a _ (swept s hr Y hy)
  have k : AnalyticAt ℂ (fun _ : ι → Cut.Space => c + energy (source u v)) Y := analyticAt_const
  exact ((k.sub ((regular _).comp d)).add (m.comp (f:=fun X => X - source u v) d)).cexp'

#print axioms analytic

end Station

end YMCS.Level.PureGuard
