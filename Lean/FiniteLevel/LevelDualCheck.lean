import LevelDualPhase
import LevelModeEnd
/-!
# The new physical test no longer requires checking any zeros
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
open Comparison Cells Prediction Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Contour

def Check (ε D : ℝ) (k : ℕ) {β : ℝ} {A : Field (fine l M) → ℝ}
    (E : Branch l M β 1 A) (I : Laws (fine l M)) (h δ t : ℝ) :=
  ∀ u : Space M, ‖u‖ ≤ h/2 →
    ∀ Z : Form (Slice.bare l M 1 (normalizedAction β A) (lift u) (E.center (lift u))),
      ∃ P, Pair ε D β k (δ/t) P ∧
        ∀ X ∈ Comparison.Window.balls l M (δ/t), varying Z I.a t X = Complex.exp (P X)

theorem Check.test {D β τ h δ t : ℝ} {k : ℕ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β 1 A} {I : Laws (fine l M)}
    (y : Check ε D k E I h δ t) (he : Budget ε)
    (d : 0 ≤ D) (p : 0 < τ) (q : 4*D ≤ τ*ε)
    (g : 0 < β) (hr : 0 < δ/t) :
    CubeTest.Check ν E I h δ t (Joint.radius β τ k) := by
  intro u hu Z
  obtain ⟨P₀,a,e⟩ := y u hu Z
  have h₀ := a.both he.pos d p q g
  exact ⟨P₀,⟨h₀.ct hr,e⟩,h₀.all ν he hr⟩

#print axioms Check.test

end Source

end YMCS.Level.PureGuard
