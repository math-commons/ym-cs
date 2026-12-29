import StationaryPlan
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

variable {P : Allowance → Layer t → Prop} (u : Plan l τ hr t P)

inductive Applied (β₀ : ℝ) :
    ℕ → (N : Shape) → ℝ → Schur.Cov N → (Field N → ℝ) → Prop where
  | bare (N : Shape) (p : 0 < β₀) :
    Applied β₀ 0 N β₀ (Schur.wilson N) (fun U => β₀ * Torus.energy U)
  | advance {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {B E : Branch l M β τ A}
      (past : Applied β₀ n (fine l M) β C A)
      (h : Carries hr t (u.step n) C B E) :
    Applied β₀ (n+1) M (β/l.val) (Schur.step l M τ C) E.output

variable {β₀ : ℝ}
theorem prepared {n : ℕ} {N : Shape} {J : Schur.Cov N} {F : Field N → ℝ}
    (h : Applied u β₀ n N β J F) :
    Ready τ hr (u.book n) β J F := by
  cases h with
  | bare N p => exact u.beginAt N _ p
  | @advance n _ _ _ _ _ _ _ h =>
    rw [u.after n]
    exact h.2.2

theorem all_depths (ht : 0 < τ) (hl : 2 ≤ l.val) (a : 0 < β₀) (n : ℕ) (N : Shape) :
    ∃ J F, Applied u β₀ n N (β₀/l.val^n) J F := by
  induction n generalizing N with
  | zero => rw [pow_zero,div_one]; exact ⟨_,_,.bare N a⟩
  | succ n ih =>
    obtain ⟨J,F,g⟩ := ih (fine l N)
    obtain ⟨B,E,m⟩ := Available.advance (u.ready n) ht hl (prepared u g)
    rw [pow_succ,← div_div]
    exact ⟨_,_,.advance g m⟩

def lowerSize (w : Allowance) (s : Layer t) :=
  min (min w.y w.q) (min s.b (min s.next.y s.next.q))

theorem prefix_width (n : ℕ) :
    ∃ z : ℝ, 0 < z ∧ ∀ i ≤ n, z ≤ lowerSize (u.book i) (u.step i) := by
  let z := fun i => lowerSize (u.book i) (u.step i)
  have e : ∀ i, 0 < z i :=
    fun i => lt_min (lt_min (u.book i).analytic (u.book i).real)
      (lt_min (u.step i).input (lt_min (u.step i).next.analytic (u.step i).next.real))
  have f : (range (n+1)).Nonempty := ⟨n,by simp⟩
  exact ⟨(range (n+1)).inf' f z,by simp [e],fun i j =>
    inf'_le z (mem_range.mpr (Nat.lt_succ_of_le j))⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
