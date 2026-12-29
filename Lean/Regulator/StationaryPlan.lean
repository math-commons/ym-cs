import LayerStep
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

variable {w : Allowance} {s : Layer t}

theorem Available.advance (a : Available l τ hr w t s) (ht : 0 < τ) (hl : 2 ≤ l.val)
    (u : Ready τ hr w β C A) :
    ∃ B E : Branch l M β τ A, Carries hr t s C B E := by
  obtain ⟨B,_⟩ := next_solution u.old ht hl
  exact ⟨B,a u B⟩

/-- The next grid can prescribe its own reserve inside the preceding link ball. -/
def Reserve (w : Allowance) (s : Layer t) := s.d ≤ w.q/4 ∧ s.b ≤ w.y

def Serves (τ : ℝ) (l : ℕ+) (hr : 0 ≤ r) (t : ℝ)
    (filter : Allowance → Layer t → Prop) :=
  ∀ w : Allowance, ∃ s : Layer t, Available l τ hr w t s ∧ Reserve w s ∧ filter w s

theorem provision (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < r)
    (p : 0 < t) (a : t ≤ 1/2) (sol : Solvers l τ g.le t)
    (δ : ℝ → ℝ → ℝ) (e : ∀ b K, 0 < b → 0 ≤ K → 0 < δ b K) :
    Serves τ l g.le t (fun _ s => s.σ ≤ δ s.b s.cost) := by
  intro w
  obtain ⟨b,K,f,x,k,c⟩ := layer_step l hl ht g p a sol w
  have u := w.real
  obtain ⟨s,y,z,h,i,j⟩ := c _ (w.q/4) (e _ _ f k) (by positivity)
  exact ⟨s,j,⟨i,y.le.trans x⟩,by simpa only [y,z] using h⟩

structure Plan (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (t : ℝ)
    (filter : Allowance → Layer t → Prop) where
  book : ℕ → Allowance
  step : ℕ → Layer t
  beginAt : ∀ N : Shape, ∀ β, 0 < β →
    Ready τ hr (book 0) β (Schur.wilson N) (fun U => β * Torus.energy U)
  after : ∀ n, book (n+1) = (step n).next
  ready : ∀ n, Available l τ hr (book n) t (step n)
  gap : ∀ n, Reserve (book n) (step n)
  request : ∀ n, filter (book n) (step n)

theorem plan {P : Allowance → Layer t → Prop} (h : Serves τ l hr t P) :
    Nonempty (Plan l τ hr t P) := by
  obtain ⟨w,y⟩ := initial l τ hr
  choose s ok gap req using h
  let u := Nat.rec (motive := fun _ => Allowance) w (fun _ x => (s x).next)
  exact ⟨⟨u,s ∘ u,y,fun _ => rfl,fun n => ok (u n),fun n => gap (u n),fun n => req (u n)⟩⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
