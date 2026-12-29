import LevelDualMix
/-!
# Continuity of both traces from the local analytic representations alone
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
variable {γ : Type} [Fintype γ] (U : Input ι γ r) (z : ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {L H : Modes l M → ℂ} {κ b R : ℝ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
omit [Fintype ι] in
lemma continuous_in : Continuous (realIn (ι:=ι)) :=
  continuous_pi fun i => Cut.inject.continuous.comp (continuous_apply i)

lemma continuous_field (w : Vec ι) : Continuous (field w) := by
  unfold field Cut.dot
  fun_prop

theorem Represents.ct (hr : 0 < r) (f : Represents κ r L) :
    ContinuousOn L (balls l M r) := by
  obtain ⟨A,_,V,w,c,e,t,h⟩ := f
  refine ContinuousOn.congr (f:=fun x => c + field w (realIn x) + sumAt V (realIn x)) ?_ h
  apply ContinuousOn.add ((continuous_const.add
    ((continuous_field w).comp continuous_in)).continuousOn)
  intro x hx
  have b : ‖realIn x‖ < 5*r := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) (by linarith)
    intro i
    exact (Cut.short _).trans (by simpa using hx i)
  have a : AnalyticAt ℂ (sumAt V) (realIn x) :=
    Finset.analyticAt_fun_sum _ fun i _ => (V.ctrl i).reg _ b
  exact (a.continuousAt.comp continuous_in.continuousAt).continuousWithinAt

#print axioms Represents.ct

end Source

end YMCS.Level.PureGuard
