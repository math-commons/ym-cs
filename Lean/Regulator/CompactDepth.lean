import CutHistory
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
variable {u : Sequence l τ hr m t} {N : Shape} {β₀ : ℝ} {k : ℤ}
  {cuts : ℕ → ℝ} {n : ℕ}

theorem extend_integrated {I J : Laws (fine l M)}
    (v : Integrated u N β₀ k cuts n (fine l M) β C A I J T)
    (hl : 2 ≤ l.val) (ht : 0 < τ)
    (a : Supports l τ hr (u.book n) (u.step n) δ)
    (z : 0 < cuts n) (e : cuts n ≤ δ) :
    ∃ C A I J T, Integrated u N β₀ k cuts (n+1) M (β/l.val) C A I J T := by
  have m₀ := prepared u v.realized.1
  obtain ⟨B,E,c⟩ := Available.advance (u.ready n) ht hl m₀
  let ε := Real.sqrt (l.val/β)
  have hb := m₀.coupling
  have p : 0 < ε := by unfold ε; positivity
  have w : β*ε^2 = l.val := by
    unfold ε
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨D₀,f⟩ := a m₀ c p z e
  exact ⟨_,_,_,_,_,.advance v c p z w (by unfold heat; positivity) f⟩

def inputGrid (l : ℕ+) (n : ℕ) (M : Shape) := (fine l)^[n] M

def Within (cuts : ℕ → ℝ) (n : ℕ) (δ : ℝ) :=
  ∀ i < n, 0 < cuts i ∧ cuts i ≤ δ

theorem integrate_all (u : Sequence l τ hr m t) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (o : 0 < β₀) (k : ℤ) (n : ℕ) (M : Shape)
    (a : ∀ i < n, Supports l τ hr (u.book i) (u.step i) δ)
    (c : Within cuts n δ) :
    ∃ C A I J T, Integrated u (inputGrid l n M) β₀ k cuts n M (β₀/l.val^n) C A I J T := by
  induction n generalizing M with
  | zero =>
    rw [pow_zero,div_one]
    exact ⟨_,_,_,_,_,.start o⟩
  | succ n ih =>
    obtain ⟨C,A,I,J,T,v⟩ := ih (fine l M) (fun i h => a i (Nat.lt_succ_of_lt h))
      (fun i h => c i (Nat.lt_succ_of_lt h))
    obtain ⟨z,e⟩ := c n (Nat.lt_succ_self _)
    rw [pow_succ,← div_div]
    exact extend_integrated v hl ht (a n (Nat.lt_succ_self _)) z e

end
end YMCS.Torus.Vacuum.Slice.Continuation
