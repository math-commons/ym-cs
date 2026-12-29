import LoggedHistory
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

open Comparison
variable {T : Axis → Series Axis}

open MeasureTheory
open Forest (LawIndex component Profile)
variable {δ ε m H : ℝ} {u : Sequence l τ hr m t}
  {N : Shape} {β₀ : ℝ} {k : ℤ} {cuts : ℕ → ℝ}
  {n : ℕ} {E : Branch l M β τ A} {J : Laws (fine l M)}

variable {v : Schedule u k} (y : Envelope v n) {j : ℕ}
    {C₁ : Schur.Cov M} {A₁ : Field M → ℝ} {I₁ J₁ : Laws M} {T₁ : Profile M}


theorem Integrated.logs (f : Integrated u N β₀ k cuts j M β C₁ A₁ I₁ J₁ T₁)
    (c : permitted l β₀ cuts n y.cut) (hj : j ≤ n) :
    Logged y N β₀ cuts j M β C₁ A₁ I₁ J₁ T₁ := by
  induction f with
  | start p => exact .start p
  | @advance j M β C A B E I J T D₀ ε past a p z e h fit ih =>
    have le : j < n := hj
    have prev := ih (Nat.le_of_lt le)
    obtain ⟨b,b'⟩ := c j le
    have q : noiseAt l β₀ j = ε := by
      rw [noiseAt,← coupling_eq past.realized.1,← e,
        mul_div_cancel_left₀ _ past.identifies.1.coupling.ne',Real.sqrt_sq p.le]
    rw [q] at b
    obtain ⟨top,k₀⟩ := y.caps j le
    obtain ⟨f₁,g₁⟩ := (v.stage j).2 past.identifies.1 a past.identifies.2.2.1
      prev.local_log p b (b'.trans top) e fit h
    rw [← v.next j] at f₁
    have x := y.led (j+1) hj
    rw [v.next j] at x
    exact .advance prev a le p z e h fit (g₁.restrict x p y.pos k₀) f₁

variable {y}
theorem Logged.uniform (f : Logged y N β₀ cuts j M β C₁ A₁ I₁ J₁ T₁) (hj : j ≤ n) :
    HasLog y.book A₁ J₁ ∧
      (∀ u : AngleSlot M → ℝ, Propagation.Box u →
        lift (atField y.book.ρ u) ∈ T₁.Q ∧
        ∀ i, component J₁ i (lift (atField y.book.ρ u)) = T₁.val i (lift (atField y.book.ρ u))) := by
  refine ⟨f.local_log.restrict (y.led j hj),?_⟩
  cases f with
  | start => exact fun _ _ => ⟨Set.mem_univ _,fun _ => rfl⟩
  | @advance j M β C A B E I J T D₀ ε past a le p z e h fit masks val =>
    have v₀ := Integrated.advance past.forget a p z e h fit
    have z₀ : InsideDisk (u.book (j+1)) y.book.ρ :=
      inside_down (v.inside j) y.book.pos (y.led _ hj).1
    exact fun u hu => ⟨v₀.read.1 (z₀ hu),v₀.identifies.2.1 _ (z₀ hu)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
