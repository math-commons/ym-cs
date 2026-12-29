import PhysicalAnalytic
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


def Envelope.radius := min y.cut y.book.ρ
lemma Envelope.rp : 0 < y.radius := lt_min y.pos y.book.pos

theorem analytic_input {U : Field M → ℝ} (f : Paid hr K ρ β U) (hb : 0 < β)
    (a : Space M) (p : 0 < ρ) (h : ‖a‖ < ρ) :
    ContDiffAt ℝ ω (fun x => (U (lift x):ℂ)) a := by
  obtain ⟨G,_,e⟩ := f
  have c := generic_analytic (J := fun V => (normalizedAction β U V:ℂ)) G p
    (fun u hu => (e u hu).symm) a h
  have f : (fun x => (U (lift x):ℂ)) =
      fun x => (normalizedAction β U (lift x):ℂ) * (β:ℂ) := by
    funext x
    rw [← Complex.ofReal_mul,normalizedAction,div_mul_cancel₀ _ hb.ne']
  rw [f]
  exact c.mul contDiffAt_const

variable {y}
theorem Logged.regular (f : Logged y N β₀ cuts j M β C₁ A₁ I₁ J₁ T₁) (hj : j ≤ n)
    (i : LawIndex) (a : Space M) (h : ‖a‖ < y.radius) :
    component J₁ i (lift a) ≠ 0 ∧
    ContDiffAt ℝ ω (fun x => component J₁ i (lift x)) a ∧
    T₁.val i (lift a) = component J₁ i (lift a) := by
  obtain ⟨k,b⟩ := f.uniform hj
  obtain ⟨c,G,_,z⟩ := k i
  have e := f.forget.identifies.1
  have w₀ := lt_min_iff.mp h
  have h₀ := w₀.1.trans_le (le_min_iff.mp (le_min_iff.mp (y.floor j hj)).1).1
  have pos := (Schur.history (tower_properties (data e.old).2.1).1).1
  have u := density_analytic z y.book.pos _ w₀.2
    (analytic_input e.disk pos a (u.book j).analytic h₀)
  obtain ⟨s₀,t₀⟩ := on_raw y.book.pos w₀.2
  have t₁ := (b _ s₀).2 i
  rw [t₀] at t₁
  exact ⟨u.1,u.2,t₁.symm⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
