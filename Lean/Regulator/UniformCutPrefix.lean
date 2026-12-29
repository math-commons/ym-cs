import CompactDepth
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
variable {n : ℕ} {cuts : ℕ → ℝ} {β₀ : ℝ} {k : ℤ}

theorem caps (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (n₀ : Coercive l τ m H)
    (u : Sequence l τ g.le m t) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i ≤ n, δ ≤ lowerSize (u.book i) (u.step i)) ∧
      ∀ i < n, Supports l τ g.le (u.book i) (u.step i) δ := by
  obtain ⟨e,z,u₀⟩ := prefix_width u n
  choose d j b₀ using fun i => threshold g p a ht hm hH n₀ (u.request i) (u.gap i)
  have f : (range (n+1)).Nonempty := ⟨n,by simp⟩
  have w₁ : 0 < (range (n+1)).inf' f d := by simp [j]
  refine ⟨_,lt_min z w₁,fun i a => (min_le_left _ _).trans (u₀ i a),?_⟩
  intro i v M β C A B E w c ε x k m le
  exact b₀ i w c k m (le.trans ((min_le_right _ _).trans
    (inf'_le d (mem_range.mpr (Nat.lt_succ_of_lt v)))))

/-- For every prescribed finite depth the analytic widths of the stationary
actions and the physical cut thresholds have a common positive lower bound.
The profiles use actual conditioned high integrals at every step. -/
theorem compact_prefix (l : ℕ+) (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (r m t : ℝ) (g : 0 < r) (u : Sequence l τ g.le m t),
      0 < m ∧ 0 < t ∧ t ≤ 1/2 ∧
      ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ (∀ i ≤ n, δ ≤ lowerSize (u.book i) (u.step i)) ∧
        ∀ (cuts : ℕ → ℝ), Within cuts n δ →
        ∀ (M : Shape) (β₀ : ℝ) (k : ℤ), 0 < β₀ →
        ∃ C A I J T, Integrated u (inputGrid l n M) β₀ k cuts n M (β₀/l.val^n) C A I J T ∧
          (∀ V ∈ region M (u.book n), ∀ i, component J i V = T.val i V) ∧
          (I.sub J).good ∧ (∫ V, I.a V ∂prior M) = Z (inputGrid l n M) β₀ k := by
  obtain ⟨r,m,H,t,g,hm,hH,p,a,n₀,⟨u⟩⟩ := sequence_exists l hl ht
  refine ⟨r,m,t,g,u,hm,p,a,fun n => ?_⟩
  obtain ⟨δ,y,h,s⟩ := caps g p a ht hm hH n₀ u n
  refine ⟨δ,y,h,fun cuts c M β k hb => ?_⟩
  obtain ⟨C,A,I,J,T,v⟩ := integrate_all u hl ht hb k n M s c
  exact ⟨C,A,I,J,T,v,v.identifies.2.1,v.identifies.2.2.2.2⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
