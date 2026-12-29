import LevelMicroStart
/-!
# The determinant link bounds hold eventually for all thermal shapes
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
variable {C₀ q S b₀ : ℝ}
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {l : ℕ+} {θ : ℝ} {p₀ : PhaseConstants}

theorem initial (g : Grid D θ k l.val) (hs : 0 < S)
    (price₁ : 49 ≤ p₀.C) (limit : p₀.κ+2*p₀.c^2 ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ R, faces R ≤ 648 →
      Links p₀ S (startRecord l n (site g.scheme R 0) (betaAt g.scheme 0) k) := by
  obtain ⟨N,u⟩ := link_start k hs price₁ limit
  obtain ⟨B,v⟩ := eventually_atTop.mp u
  filter_upwards [late_mesh g N B] with n q₀ R sz
  have e := q₀ R sz
  unfold Links
  have u₀ : Tall N (WilsonLoop.Time.Step.Thermal.grid l (site g.scheme R 0) n) := by
    rw [site_grid (B:=g.scheme) (l:=l) rfl,Nat.add_zero]
    exact e.tall
  simp only [startRecord,origin,beta_grid (B:=g.scheme) (l:=l) rfl,Nat.add_zero]
  exact v _ e.floor u₀

#print axioms initial

end Micro

end YMCS.Level.PureGuard
