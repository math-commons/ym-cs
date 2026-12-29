import LevelGuardEvent
/-!
# The real guards from forward admission and a returning small representative
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


def ReturnBound (W : Comparison.Window l M) (s a : ℝ) :=
  ∀ U V, W.cut.accept U V = 1 → flat s V → ∃ g, Small a (rotate g U)

theorem screen {W : Comparison.Window l M} (f : Forward W.cut r ρ)
    (h : r ≤ s) (k : (coarseLimit l r ρ)^2/2 ≤ s) (x : s ≤ (4*a)^2/2)
    (y : ReturnBound W s a) :
    ∃ g : Screen l M, Regular g ρ ∧ g.small = region (fine l M) r ∧
      g.large = region (fine l M) s ∧ g.beyond = region (fine l M) ((4*a)^2/2) ∧
      g.accept = event W s := by
  let g : Screen l M := {
    small := region (fine l M) r
    large := region (fine l M) s
    beyond := region (fine l M) ((4*a)^2/2)
    fail := failure M ρ
    accept := event W s
    inside := fun _ b i j t => (b i j t).trans h
    room := fun _ b i j t => (b i j t).trans x
    forward := by
      intro U p Z m
      have u := low (U:=U) m
      exact ⟨f U _ p u,fun i j t => (u.coarse p i j t).trans k⟩
    out := by
      intro U Z u
      obtain ⟨g,d⟩ := y U _ u.1 u.2
      exact small_faces g d }
  exact ⟨g,⟨borel _ _,borel _ _,borel _ _,event_meas W s,Set.Subset.rfl,
    failure_meas M ρ⟩,rfl,rfl,rfl,rfl⟩

#print axioms screen

end YMCS.Level.Noise
