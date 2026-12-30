import WSignalSource
/-!
# The physical oriented bonds read the fine signed linear current
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum (MatrixAt Chain)
variable (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) (A : List (MatrixAt n))


def directed (x : Fields N) (y : Site N) (d : Dir) :=
  if d.2 then -x 0 (y-Pi.single d.1 1) d.1 else x 0 y d.1

lemma bond_read {V : ℝ → Field N} {x : Fields N} (y : Site N) (d : Dir)
    (u : T) (h : atIdentity V (vel (asSpace x)))
    (p : Jet (fun s => ((bond y d).hol (V s)).val) (Colour.lie u)) :
    directed x y d = u 0 := by
  obtain ⟨j,c⟩ := d
  cases c
  · simp only [bond,Leg.hol,Links.along,links,Bool.false_eq_true,if_false,mul_one] at p
    have g := ((h (y,j)).2 0 0).unique (p.2 0 0)
    have b := congrArg Complex.im g
    simpa [Colour.lie,vel,Vacuum.algebra,asSpace,directed] using b
  · simp only [bond,Leg.hol,Links.along,links,if_true,mul_one] at p
    have g := ((Prediction.inverse (g:=fun s => V s (y-Pi.single j 1,j))
      (h _)).2 0 0).unique (p.2 0 0)
    have b := congrArg Complex.im g
    simpa [Colour.lie,vel,Vacuum.algebra,asSpace,directed] using b

lemma read_by_slots (t b : ℝ)
    (g : ∀ x, f x = ∑ j, w j * directed x (C.x j) (C.dir j)) :
    Reader C t b w f := by
  intro V x u h p
  rw [g x]
  exact sum_congr rfl fun j _ => congrArg (w j * ·) (bond_read _ _ _ h (p j))

#print axioms directed
#print axioms bond_read
#print axioms read_by_slots
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
