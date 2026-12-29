import ExactWindowProfile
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

open Comparison Comparison.Window
open scoped Matrix.Norms.L2Operator
variable {E : Branch l M β τ A} {m H α : ℝ} {w : Allowance} {s : Layer t}
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {δ ε : ℝ} {V : Field M} {D₀ : Window l M}
  {J : Laws (fine l M)} {T : Profile (fine l M)} {z : Allowance}
variable (u : Sequence l τ hr m t) (N : Shape) (β₀ : ℝ) (k : ℤ)
  (cuts : ℕ → ℝ)

/-- These are the actual regulator cuts. The two histories and the local
high integrals are recorded with the same windows and coupling. -/
inductive Integrated : ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) →
    Laws M → Laws M → Profile M → Prop where
  | start (p : 0 < β₀) :
    Integrated 0 N β₀ (Schur.wilson N) (fun U => β₀ * Torus.energy U)
      (Laws.start N β₀ k) (Laws.start N β₀ k) (Profile.initial N β₀ k)
  | advance {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {B E : Branch l M β τ A} {I J : Laws (fine l M)}
      {T : Profile (fine l M)} {D₀ : Window l M} {ε : ℝ}
      (past : Integrated n (fine l M) β C A I J T)
      (c : Carries hr t (u.step n) C B E)
      (p : 0 < ε) (z : 0 < cuts n) (units : β * ε^2 = (l.val:ℝ)) (h : 0 ≤ heat τ ε)
      (fit : WindowStep (u.book n) (u.step n).next E D₀ ε (cuts n)) :
    Integrated (n+1) M (β/l.val) (Schur.step l M τ C) E.output
      (I.out (Cut.whole l M) h) (J.out D₀.cut h) (nextProfile T fit)

variable {u N β₀ k cuts}
  {n : ℕ} {I₁ J₁ : Laws M} {A₁ : Field M → ℝ} {C₁ : Schur.Cov M} {T₁ : Profile M}
  (v : Integrated u N β₀ k cuts n M β C₁ A₁ I₁ J₁ T₁)
include v

theorem Integrated.realized :
    Applied u β₀ n M β C₁ A₁ ∧ Physical (Laws.start N β₀ k) I₁ J₁ := by
  induction v with
  | start p => exact ⟨.bare _ p,.start⟩
  | advance _ c _ _ _ h _ ih => exact ⟨.advance ih.1 c,.step ih.2 _ h⟩

theorem Integrated.read :
    region M (u.book n) ⊆ T₁.Q ∧ T₁.exact J₁ := by
  induction v with
  | start => exact ⟨Set.subset_univ _,fun _ _ _ => rfl⟩
  | @advance n _ _ _ _ _ _ _ _ _ _ _ past _ p z _ h f ih =>
    rw [u.after n]
    exact ⟨Set.Subset.rfl,step_exact f p z h past.realized.2.canonical.1 ih.2 ih.1⟩

theorem Integrated.identifies :
    Ready τ hr (u.book n) β C₁ A₁ ∧
    (∀ V ∈ region M (u.book n), ∀ i, component J₁ i V = T₁.val i V) ∧
    J₁.Regular ∧ J₁.good ∧ (I₁.sub J₁).good ∧ (∫ V, I₁.a V ∂prior M) = Z N β₀ k :=
  ⟨prepared u v.realized.1,fun V a => v.read.2 V (v.read.1 a),v.realized.2.canonical⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
