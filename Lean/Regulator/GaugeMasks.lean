import PhysicalMaskRotation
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

theorem identical_masks {R' : Field M} {U' : Field (fine l M)} {F : Field (fine l M) → ℝ}
    (W : Form (Slice.bare l M τ F R U)) (W' : Form (Slice.bare l M τ F R' U'))
    {J : Field (fine l M) → ℂ} (adm : Slice.Admitted J)
    (g : Frames M) (x : R' = rotate g R) (y : U' = rotate (expand l M g) U)
    (h : Previous F U g) (p : 0 < ε) (e : 0 < δ) :
    maskedValue W J ε δ = maskedValue W' J ε δ := by
  subst R' U'
  exact masked_rotation W W' adm h p e

theorem gauge_masks {J : Field (fine l M) → ℂ} (adm : Slice.Admitted J)
    (p : 0 < ε) (e : 0 < δ)
    (small : ∀ u : AngleSlot M → ℝ, Propagation.Box u → Small q (lift (atField ρ u)))
    (co : Matched E m H q)
    {L : Pieces l M} (data : ∀ u, Propagation.Box u → maskData E J ρ ε δ L u) :
    gaugePieces ρ L := by
  intro u v hu hv k s₀ i D
  obtain ⟨W,d₁⟩ := data u hu
  obtain ⟨W',d₂⟩ := data v hv
  have a := small u hu
  have b := small v hv
  rw [s₀] at b
  have f := (congrArg E.center s₀).trans (co.1 _ _ a b)
  have w₀ := identical_masks W W' adm k s₀ f (co.2.2.2 _ _ a b) p e
  apply YMCS.RootSplit.invert (f := fun D => evaluateReal (L i D) u)
    (g := fun D => evaluateReal (L i D) v) _ D
  intro Q
  exact (d₁.localSum i Q).trans
    ((congrArg (fun Z => YMCS.RootSplit.delta Z i Q) w₀).trans (d₂.localSum i Q).symm)

end
end YMCS.Torus.Vacuum.Slice.Continuation
