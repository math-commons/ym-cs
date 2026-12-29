import LevelDualReal
/-!
# Two analytic estimates suffice simultaneously at every point of the growing tilt disk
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
def Both (ε r R : ℝ) (P : Modes l M → ℂ) :=
  ∃ b, 0 ≤ b ∧ 2*R*b ≤ ε/2 ∧
    Represents (ε/2) r (fun X => ((P X).re : ℂ)) ∧ Represents b r (fun X => ((P X).im : ℂ))

theorem Both.all (h : Budget ε) (hr : 0 < r) (p : Both ε r R P) :
    ∀ z ∈ Metric.ball (0:ℂ) (2*R), CubeTest.part ν r P z ≠ 0 := by
  obtain ⟨b,hb,k,y,t⟩ := p
  intro w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  apply nonzero ν h hr
  exact Represents.mix w hr y t (by nlinarith)

theorem Both.ct (hr : 0 < r) (p : Both ε r R P) :
    ContinuousOn P (balls l M r) := by
  obtain ⟨b,_,_,y,t⟩ := p
  refine ((y.ct hr).add ((t.ct hr).mul (continuousOn_const (c:=Complex.I)))).congr ?_
  exact fun x _ => (Complex.re_add_im (P x)).symm

#print axioms Both.all
#print axioms Both.ct

end Source

end YMCS.Level.PureGuard
