import WindowTransport
import ThreeLogDisk
import UniformCutPrefix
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


structure Schedule (u : Sequence l τ hr m t) (k : ℤ) where
  led : ℕ → Ledger
  gains : ℕ → Gain
  init : ∀ (N : Shape) (β : ℝ), HasLog (led 0) (fun U => β * Torus.energy U) (Laws.start N β k)
  next : ∀ i, led (i+1) = (gains i).out
  stage : ∀ i, Transports l τ hr (u.book i) (u.step i) (led i) (gains i)

theorem arrange (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2) (hm : 0 < m) (hh : 0 < H)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (f : Coercive l τ m H)
    (u : Sequence l τ g.le m t) (k : ℤ) : Nonempty (Schedule u k) := by
  obtain ⟨w,b⟩ := start_disk k
  choose h e using fun i w => earn_step (g := g) p a hm hh hl (u.book i) w ht f (u.request i)
  let book := Nat.rec (motive := fun _ => Ledger) w (fun i v => (h i v).out)
  exact ⟨⟨book,fun i => h i (book i),b,fun _ => rfl,fun i => e i (book i)⟩⟩

variable (v : Schedule u k)
include v
theorem Schedule.inside (n : ℕ) :
    InsideDisk (u.book (n+1)) (v.led (n+1)).ρ := by
  rw [v.next,u.after]
  exact (v.stage n).1

theorem Schedule.finite (n : ℕ) :
    ∃ z, 0 < z ∧ ∀ i < n, z ≤ (v.gains i).cap ∧ z ≤ (v.gains i).κ := by
  let y := fun i => min (v.gains i).cap (v.gains i).κ
  have p (i) : 0 < y i := lt_min (v.gains i).cp (v.gains i).kp
  have s : (range (n+1)).Nonempty := ⟨n,by simp⟩
  exact ⟨_,show 0 < (range (n+1)).inf' s y from by simp [p],
    fun i h => le_min_iff.mp (inf'_le y (mem_range.mpr (Nat.lt_succ_of_lt h)))⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
