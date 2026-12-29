import RestrictMasks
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


variable (v : Schedule u k)
lemma widen (a b : Ledger) : ∃ w, FitsIn w a ∧ FitsIn w b := by
  exact ⟨⟨min a.ρ b.ρ,lt_min a.pos b.pos,min a.r b.r,lt_min a.rate b.rate,max a.K b.K,
    a.nn.trans (le_max_left _ _)⟩,
    ⟨min_le_left _ _,min_le_left _ _,le_max_left _ _⟩,
    min_le_right _ _,min_le_right _ _,le_max_right _ _⟩

lemma Schedule.common (n : ℕ) : ∃ w, ∀ i ≤ n, FitsIn w (v.led i) := by
  induction n with
  | zero =>
    refine ⟨v.led 0,fun i h => ?_⟩
    rw [Nat.eq_zero_of_le_zero h]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨w,f,g⟩ := widen a (v.led (n+1))
    refine ⟨w,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with e | e
    · rw [e]; exact g
    obtain ⟨x,y,z⟩ := h i (Nat.le_of_lt_succ e)
    exact ⟨f.1.trans x,f.2.1.trans y,z.trans f.2.2⟩

structure Envelope (v : Schedule u k) (n : ℕ) where
  book : Ledger
  cut : ℝ
  pos : 0 < cut
  led : ∀ i ≤ n, FitsIn book (v.led i)
  floor : ∀ i ≤ n, cut ≤ lowerSize (u.book i) (u.step i)
  caps : ∀ i < n, cut ≤ (v.gains i).cap ∧ cut ≤ (v.gains i).κ
  fits : ∀ i < n, Supports l τ hr (u.book i) (u.step i) cut

theorem choose_envelope {g : 0 < r} (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (n₀ : Coercive l τ m H)
    {u : Sequence l τ g.le m t} (v : Schedule u k) (n : ℕ) : Nonempty (Envelope v n) := by
  obtain ⟨δ,y,h,s⟩ := caps g p a ht hm hH n₀ u n
  obtain ⟨z,q,b⟩ := v.finite n
  obtain ⟨w,e⟩ := v.common n
  refine ⟨⟨w,min δ z,lt_min y q,e,fun i hi => (min_le_left _ _).trans (h i hi),
    fun i hi => ⟨(min_le_right _ _).trans (b i hi).1,(min_le_right _ _).trans (b i hi).2⟩,
    ?_⟩⟩
  intro i hi M β C A B E x a ε d ep dp de
  exact s i hi x a ep dp (de.trans (min_le_left _ _))

end
end YMCS.Torus.Vacuum.Slice.Continuation
