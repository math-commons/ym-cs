import LevelGuardScale
/-!
# A uniform real screen from chart rows and the pure representative estimate
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


variable {δ D L : ℝ}

theorem chart_screen (l : ℕ+) (x : 0 < δ) (d : 0 < D) (y : 0 < L)
    (v : 0 < u) (w : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ ∀ σ : ℝ, 0 < σ →
      ∃ (p : ℝ) (m : ℕ) (e : ℝ), 0 < p ∧ p ≤ σ ∧ 0 < e ∧
      ∀ s : ℝ, 0 < s → s ≤ e →
      ∃ r : ℝ, 0 < r ∧ r < s ∧
      ∀ {M : Shape} {t a : ℝ} {Q : Set (Field M)} {P : Comparison.Window.Sweep l M}
        (C : Comparison.Window.Chart Q (δ/t) P), 0 < t → Tall m M →
        (∀ V, Small p V → V ∈ Q) → (∀ V, Small p V → ChartRows P V t q D L) →
        (∀ V, Small p V → ∀ X ∈ Comparison.Window.balls l M (δ/t), Small a (P V X)) →
        s ≤ (4*a)^2/2 →
        ∃ g : Screen l M, Regular g r ∧ g.small = region (fine l M) r ∧
          g.large = region (fine l M) s ∧ g.beyond = region (fine l M) ((4*a)^2/2) ∧
          g.accept = event (restrictTo C.window u b) s := by
  obtain ⟨q,hq,h⟩ := forward_threshold l GaugeCover.input x d y v w
  refine ⟨q,hq,?_⟩
  intro σ hσ
  obtain ⟨p,m,h₀,hp,pσ,hh,f⟩ := h σ hσ
  obtain ⟨m₁,e,he,i⟩ := GaugeCover.input p hp
  refine ⟨p,max m m₁,e,hp,pσ,he,?_⟩
  intro s hs se
  obtain ⟨r,j,o,c,z⟩ := lower l hs hh
  refine ⟨r,j,o,?_⟩
  intro M t a Q P C ht g domain rows smooth size
  have a₁ : Tall m M := fun i => (le_max_left _ _).trans (g i)
  have a₂ : Tall m₁ M := fun i => (le_max_right _ _).trans (g i)
  have fr : SmallFrames p s M :=
    fun V d => i M a₂ V (fun x i j => (d x i j).trans se)
  exact screen (shrink (f C ht a₁ domain rows) c.le) o.le z.le size (back C fr domain smooth)

#print axioms chart_screen

end YMCS.Level.Noise
