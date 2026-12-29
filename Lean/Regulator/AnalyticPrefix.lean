import HistoryAudit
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


def RunAll (y : Envelope v n) :=
  ∀ (cuts : ℕ → ℝ) (β₀ : ℝ), 0 < β₀ → permitted l β₀ cuts n y.cut →
    ∀ (j : ℕ), j ≤ n → ∀ M : Shape,
      ∃ C A I J T, Logged y (inputGrid l j M) β₀ cuts j M (β₀/l.val^j) C A I J T ∧
        HasLog y.book A J ∧
        (∀ V ∈ region M (u.book j), ∀ i, component J i V = T.val i V) ∧
        J.Regular ∧ J.good ∧ (I.sub J).good ∧
        (∫ V, I.a V ∂prior M) = Z (inputGrid l j M) β₀ k

theorem run_all (hl : 2 ≤ l.val) (ht : 0 < τ) : RunAll y := by
  intro cuts β₀ p c j le M
  obtain ⟨C,A,I,J,T,f⟩ := integrate_all u hl ht p k j M
    (fun i hi => y.fits i (hi.trans_le le))
    (cuts := cuts) (fun i hi => ⟨(noise_pos l p i).trans_le (c i (hi.trans_le le)).1,
      (c i (hi.trans_le le)).2⟩)
  have z := f.logs y c le
  exact ⟨_,_,_,_,_,z,(z.uniform le).1,f.identifies.2⟩

/-- The constants precede the periods, the coupling and the actual cut choices.
They can depend on the prescribed maximum number of integrations. -/
theorem interacting_prefix (l : ℕ+) (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (r m t : ℝ) (g : 0 < r) (u : Sequence l τ g.le m t),
      0 < m ∧ 0 < t ∧ t ≤ 1/2 ∧ ∀ k, ∃ v : Schedule u k,
        ∀ n, ∃ y : Envelope v n, RunAll y := by
  obtain ⟨r,m,H,t,g,hm,hH,p,a,n₀,⟨u⟩⟩ := sequence_exists l hl ht
  refine ⟨r,m,t,g,u,hm,p,a,fun k => ?_⟩
  obtain ⟨v⟩ := arrange g p a hm hH hl ht n₀ u k
  refine ⟨v,fun n => ?_⟩
  obtain ⟨y⟩ := choose_envelope (g := g) p a ht hm hH n₀ v n
  exact ⟨y,run_all y hl ht⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
