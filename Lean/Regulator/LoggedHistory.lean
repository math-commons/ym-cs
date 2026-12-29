import CommonLedger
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


variable {v : Schedule u k} (y : Envelope v n)
def noiseAt (l : ℕ+) (β : ℝ) (i : ℕ) := Real.sqrt (l.val/(β/l.val^i))

def permitted (l : ℕ+) (β : ℝ) (cuts : ℕ → ℝ) (n : ℕ) (δ : ℝ) :=
  ∀ i < n, noiseAt l β i ≤ cuts i ∧ cuts i ≤ δ

lemma noise_pos (l : ℕ+) (hb : 0 < β) (i : ℕ) : 0 < noiseAt l β i := by
  unfold noiseAt
  positivity

theorem coupling_eq {C₁ : Schur.Cov M} {A₁ : Field M → ℝ}
    (e : Applied u β₀ n M β C₁ A₁) :
    β = β₀ / (l.val:ℝ)^n := by
  induction e with
  | bare => rw [pow_zero,div_one]
  | advance _ _ ih => rw [pow_succ,← div_div,ih]

variable (N : Shape) (β₀ : ℝ) (cuts : ℕ → ℝ)

/-- The same cuts, generation of the laws and physical coupling occur in
the analytic estimates and the exact compact-link integration. -/
inductive Logged : ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) →
    Laws M → Laws M → Profile M → Prop where
  | start (p : 0 < β₀) :
    Logged 0 N β₀ (Schur.wilson N) (fun U => β₀ * Torus.energy U)
      (Laws.start N β₀ k) (Laws.start N β₀ k) (Profile.initial N β₀ k)
  | advance {j : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {B E : Branch l M β τ A} {I J : Laws (fine l M)}
      {T : Profile (fine l M)} {D₀ : Window l M} {ε : ℝ}
      (past : Logged j (fine l M) β C A I J T)
      (c : Carries hr t (u.step j) C B E) (len : j < n)
      (p : 0 < ε) (z : 0 < cuts j) (units : β * ε^2 = (l.val:ℝ)) (h : 0 ≤ heat τ ε)
      (fit : WindowStep (u.book j) (u.step j).next E D₀ ε (cuts j))
      (masks : MaskedLogs y.book.rate.le y.cut y.book.ρ ε (cuts j) E J)
      (value : HasLog (v.led (j+1)) E.output (J.out D₀.cut h)) :
    Logged (j+1) M (β/l.val) (Schur.step l M τ C) E.output
      (I.out (Cut.whole l M) h) (J.out D₀.cut h) (nextProfile T fit)

variable {N β₀ cuts} {j : ℕ} {C₁ : Schur.Cov M} {A₁ : Field M → ℝ}
    {I₁ J₁ : Laws M} {T₁ : Profile M} {y}

theorem Logged.forget (f : Logged y N β₀ cuts j M β C₁ A₁ I₁ J₁ T₁) :
    Integrated u N β₀ k cuts j M β C₁ A₁ I₁ J₁ T₁ := by
  induction f with
  | start p => exact .start p
  | advance _ c _ p z e h fit _ _ ih => exact .advance ih c p z e h fit

theorem Logged.local_log (f : Logged y N β₀ cuts j M β C₁ A₁ I₁ J₁ T₁) :
    HasLog (v.led j) A₁ J₁ := by
  cases f with
  | start => exact v.init _ _
  | advance _ _ _ _ _ _ _ _ _ log => exact log

end
end YMCS.Torus.Vacuum.Slice.Continuation
