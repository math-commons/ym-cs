import EarnLaws
import RotateMasks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)
open Comparison MeasureTheory YMCS.Vertices
open Forest (LawIndex component)
open YMCS.RootSplit
variable {Λ : ℝ} {U : Field (fine l M)} {R : Field M} {I : Laws (fine l M)}

def active (D : Finset (Free l M)) (Y : Modes l M) (i : Free l M) := if i ∈ D then Y i else 0

def maskedValue {A : Field (fine l M) → ℝ} (W : Form (Slice.bare l M τ A R U))
    (J : Field (fine l M) → ℂ) (ε δ : ℝ) (D : Finset (Free l M)) :=
  ∫ X, varying W J ε (active D X) ∂YMCS.Conditioned.product volume (δ/ε)

abbrev Pieces (l : ℕ+) (M : Shape) :=
  Free l M → Finset (Free l M) → OutputSeries M

def maskData (E : Branch l M β τ A) (J : Field (fine l M) → ℂ) (ρ ε δ : ℝ)
    (L : Pieces l M) (u : AngleSlot M → ℝ) :=
  ∃ W : Form (leftAction E (atField ρ u)),
    Data (maskedValue (A := normalizedAction β A) (R := lift (atField ρ u))
      (U := E.center (lift (atField ρ u))) (τ := τ) W J ε δ)
      (fun i D => evaluateReal (L i D) u)

def prices (hr : 0 ≤ r) (K : ℝ) (L : Pieces l M) :=
  ∀ i, ∑ D, cost (w (fineMark M) hr
    (YMCS.JointMasks.frame TwoFields.Coarse.root i D)) (L i D) ≤ K

def gaugePieces (ρ : ℝ) (L : Pieces l M) :=
  ∀ u v : AngleSlot M → ℝ, Propagation.Box u → Propagation.Box v → ∀ g,
    lift (atField ρ v) = rotate g (lift (atField ρ u)) →
      ∀ i D, evaluateReal (L i D) u = evaluateReal (L i D) v

def MaskedLogs (hr : 0 ≤ r) (κ ρ ε δ : ℝ) (E : Branch l M β τ A)
    (I : Laws (fine l M)) :=
  ∀ i, ∃ L, prices hr ((ε/κ)^2) L ∧
    (∀ u, Propagation.Box u → maskData E (component I i) ρ ε δ L u) ∧ gaugePieces ρ L

lemma mask_full {A : Field (fine l M) → ℝ} (W : Form (Slice.bare l M τ A R U))
    (J : Field (fine l M) → ℂ) (ε δ : ℝ) :
    maskedValue W J ε δ univ = relative volume W ε (δ/ε) J := by
  have a (X : Modes l M) : active univ X = X := funext fun i => by simp [active]
  simp only [maskedValue,a,relative]

end
end YMCS.Torus.Vacuum.Slice.Continuation
