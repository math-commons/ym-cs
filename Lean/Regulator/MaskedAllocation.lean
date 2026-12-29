import MaskedPhysical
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

open MeasureTheory YMCS.Occurrence YMCS.OutputRow YMCS.Vertices
open TwoFields.Coarse
variable [LinearOrder (Free l M)]

variable (T : Parameters) (F₀ : TwoFields.Source l M (AngleSlot M))
  (b₀ : TwoFields.Anchors S (TwoFields.corners l M) K F₀)
  (t₀ : TwoFields.Coarse.Ready S K T)

def maskedActual (S : Scale l m₁ H₁) (T : Parameters)
    (F₀ : TwoFields.Source l M (AngleSlot M)) (u : AngleSlot M → ℝ)
    (hu : Propagation.Box u) (D : Finset (Free l M)) :=
  YMCS.Occurrence.actual (weighted S (TwoFields.corners l M) F₀) T volume D
    (YMCS.TaylorLog.decorate TwoFields.external (Conversion.coord (unitPoint u hu))
      (multiplier S (TwoFields.corners l M)))

def pieces (S : Scale l m₁ H₁) (T : Parameters) (F₀ : TwoFields.Source l M (AngleSlot M)) :
    Pieces l M :=
  YMCS.JointMasks.joint (weighted S (TwoFields.corners l M) F₀) T volume
    TwoFields.external (multiplier S (TwoFields.corners l M))

include b₀ t₀
theorem pieces_price :
    prices (rate_pos S).le ((T.t/T.u)^2) (pieces S T F₀) := by
  have p₀ : TwoFields.Coarse.place (TwoFields.corners l M) = fineMark M := by
    funext i
    change locate (parent l M (Cells.start l i.1.1)) = _
    rw [parent_start]; rfl
  intro i
  have h₀ := joint_cost S _ _ volume b₀ t₀ i
  rw [p₀] at h₀
  exact h₀

theorem mask_actual :
    Data (maskedActual S T F₀ u hu) (fun i D => evaluateReal (pieces S T F₀ i D) u) := by
  let q₁ := TwoFields.corners l M
  have h₁ := YMCS.JointMasks.plain (rate_pos S).le (size_nn q₁) (reduction S q₁)
  have b := YMCS.RootCount.row (budget S q₁ F₀ b₀ t₀)
  have hc : ∀ i, ‖(u i:ℂ)‖ ≤ 1 := fun i => by simpa using hu i
  have k := YMCS.JointMasks.read_joint _ T volume triple_dim b t₀.slack TwoFields.external h₁
    (fun i => (u i:ℂ)) hc
  have g₀ := YMCS.JointMasks.decorate_bound TwoFields.external h₁
    (fun i => (u i:ℂ)) hc
  have z₀ := YMCS.Masked.data _ T volume triple_dim b t₀.slack _ g₀
  have e : Conversion.coord (unitPoint u hu) = fun i => (u i:ℂ) := by
    funext i
    rw [Conversion.coord,unitPoint,point]
  unfold maskedActual
  rw [e]
  simp only [pieces,eval_eq _ _ hu,unitPoint]
  simp only [q₁] at k
  simp only [k]
  convert z₀ using 1

end
end YMCS.Torus.Vacuum.Slice.Continuation
