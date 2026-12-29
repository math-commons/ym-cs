import LevelPureGate
/-!
# Choose the inner and middle caps once for the entire stationary sequence
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

variable {P : Plan l τ}

def Guards (W : Comparison.Window l M) (a s r : ℝ) :=
  ∃ g : Screen l M, Regular g r ∧ g.small = Noise.region (fine l M) r ∧
    g.large = Noise.region (fine l M) s ∧ g.beyond = Noise.region (fine l M) ((4*a)^2/2) ∧
    g.accept = event W s

structure Band (P : Plan l τ) (a δ p w : ℝ) (m : ℕ) (s r : ℝ) : Prop where
  room : Room P a δ p w
  inner : 0 < r
  nested : r < s
  outer : s ≤ (4*a)^2/2
  choose : ∀ {M : Shape} {W : Comparison.Window l M}, Tall m M → Fits W p w a → Guards W a s r

theorem Room.band (h : Room P a δ p w) (ha : 0 < a) :
    ∃ (m : ℕ) (e : ℝ), 0 < e ∧ ∀ s, 0 < s → s ≤ e →
      ∃ r, Band P a δ p w m s r := by
  obtain ⟨m,e,b,f⟩ := sizes l h.pos h.width
  refine ⟨m,min e ((4*a)^2/2),by positivity,?_⟩
  intro s hs z
  obtain ⟨r,x,y,k⟩ := f s hs (le_min_iff.mp z).1
  exact ⟨r,h,x,y,(le_min_iff.mp z).2,fun t i => k t i (le_min_iff.mp z).2⟩

#print axioms Room.band

end YMCS.Level.PureGuard
