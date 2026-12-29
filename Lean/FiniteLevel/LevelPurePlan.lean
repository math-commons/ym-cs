import LevelPureWindow
import PureDisk
/-!
# Choosing the same stationary core for every period and every pure history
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

structure Plan (l : ℕ+) (τ : ℝ) where
  radius : ℝ
  width : ℝ
  hr : 0 < radius
  hw : 0 < width
  D : ℝ
  K : ℝ
  R : ℝ
  D₀ : ℝ
  δ₀ : ℝ
  J : ℝ
  ρ : ℝ
  t : ℝ
  s : ℝ
  L : ℝ
  y : ℝ
  m : ℝ
  H : ℝ
  fee : ℝ
  q : ℝ
  runs : Runs l τ hr hw D K R D₀ δ₀ J ρ t
  core : CommonCore l τ hr hw D K R D₀ δ₀ J ρ t s L y m H fee q

theorem plans (hl : 2 ≤ l.val) (ht : 0 < τ) {Z : ℝ}
    (input : Criterion.SelectedDisk l τ Z) : Nonempty (Plan l τ) := by
  obtain ⟨α,D,J,δ₀,v,_,_,j,_,g⟩ := input
  obtain ⟨_,_,R,D₀,σ,b,k,d,_,hb,_,f⟩ := g α v le_rfl
  obtain ⟨K,_,y⟩ := f α v le_rfl
  obtain ⟨ρ,⟨_,store⟩,tune,_⟩ := (y.and (Combined.tuning_again k d j K J σ b)).exists
  obtain ⟨r,_,_,_,_,runs,_⟩ := store b hb le_rfl
  obtain ⟨s,L,u,m,H,F,q,c⟩ := common_core v v D J hl ht tune r
  exact ⟨⟨α,α,v,v,D,K,R,D₀,δ₀,J,ρ,_,s,L,u,m,H,F,q,runs,c⟩⟩

def Plan.Has (P : Plan l τ) (n : ℕ) (M : Shape) (β : ℝ)
    (C : Schur.Cov M) (A : Field M → ℝ) (G : Dens M) :=
  Route l τ P.hr P.hw P.D P.K P.R P.D₀ P.δ₀ P.J P.ρ P.t n M β C A G

#print axioms plans

end YMCS.Level.PureGuard
