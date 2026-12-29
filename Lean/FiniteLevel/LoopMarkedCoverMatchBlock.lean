import LoopMarkedCoverMatchRows
/-!
# The diagonal blocks of a product are the solo Gram kernels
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {o : ℕ} (D : Panel.Family N o)
    {P : Fin i → MatrixAt n} {Q : Fin i → MatrixAt o} {R : Fin i → MatrixAt (n+o)}

variable (a : Realized C π₁ P) (f : Realized D π₁ Q) (h : Realized (C.combine D) π₁ R)
    (d₀ : 0 < δ)

include a h d₀ in
lemma low_block (x : Fin i) (j k : Fin n) :
    R x (Fin.castAdd o j) (Fin.castAdd o k) = P x j k := by
  apply common (C.combine D) π₁ C h a d₀
  all_goals simp [Family.linear,Family.combine]

include f h d₀ in
lemma high_block (x : Fin i) (j k : Fin o) :
    R x (Fin.natAdd n j) (Fin.natAdd n k) = Q x j k := by
  apply common (C.combine D) π₁ D h f d₀
  all_goals simp [Family.linear,Family.combine]

def fullRate (P : Fin i → MatrixAt n) :=
  (3/2:ℝ) * ∑ x, ∑ j, ∑ k, P x j k

def selfRate :=
  if h : ∃ P, Realized C π₁ P then fullRate h.choose else 0

include a d₀ in
lemma self_eq : selfRate C π₁ = fullRate P := by
  have y : ∃ P, Realized C π₁ P := ⟨P,a⟩
  rw [selfRate,dif_pos y,unique C π₁ y.choose_spec d₀ a]

#print axioms low_block
#print axioms high_block
#print axioms self_eq
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

