import CoverPrefix
import MassTransfer
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
variable {Q : ℕ → (ℕ → Level) → Prop} {x : ℕ → ℝ} {m : ℕ+}
  {j i N : ℕ} {γ B C E K μ : ℝ}
variable {r u : ℝ}

def ReadyAlong (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (m : ℕ+) (D C E K : ℝ) :=
  Forest.Prices p.c₀ D ∧ Along p Q ∧
    ∀ᶠ B : ℝ in atTop, ∀ n,
      (∃ x, PathLog p Q (doubled m) B n x ∧ Anchor p (doubled m) B n C x) ∧
      (∃ y, PathLog p Q (halved m) B n y ∧ Anchor p (halved m) B n E y) ∧
      positiveCost l k m B n ≤ K + 15/2 * log B

lemma Equipped.calibrate (hl : 32 ≤ l.val) (ht : 0 < τ)
    (pay : FoldBudget l k p.t p.c (rateOut p.s₂) γ K C μ)
    (ready : Equipped p γ K) (a : p.m ≤ m.val) (h : 58 ≤ m.val) :
    ∃ r : ℝ, 0 < r ∧ RateRange p m r ∧
      ∀ D, Forest.Prices p.c₀ D → ∃ S, ∀ᶠ B : ℝ in atTop, ∀ n,
        positiveCost l k m B n ≤ S + 15/2 * log B := by
  have f₀ := fun B b n => actual_centers p ready pay (by omega) ht m a (by omega) B b n
  let f : Family p m := fun B b n => (f₀ B b n).choose
  have c := fun B b n => (f₀ B b n).choose_spec
  have x := compare_finite (f := f) (by omega) h
    ⟨_,Eventually.of_forall c⟩ (cells _ _ _)
  obtain ⟨r,b,q⟩ := x.range hl ht
  exact ⟨r,b,q,fun _ pr => positive_heat pr b q (f := f) c⟩

theorem Equipped.ready_along (hl : 32 ≤ l.val) (ht : 0 < τ)
    (pay : FoldBudget l k p.t p.c (rateOut p.s₂) γ K C μ) (ready : Equipped p γ K) :
    ∃ (m : ℕ+) (D C₀ E K₀ : ℝ), ReadyAlong p (p.dataAt γ K) m D C₀ E K₀ := by
  let r : ℕ+ := ⟨p.m+58,by omega⟩
  have g : p.m ≤ r.val := by unfold r; simp
  obtain ⟨s,y,q,_⟩ := ready.calibrate hl ht pay g (by unfold r; simp)
  have along : Along p (p.dataAt γ K) := ready
  have v := q.mass_along (by omega) ht y g along 1728
  obtain ⟨j,hj,t,a,b⟩ := (v.and ((ready_shape 1728 p.C₃ p.T p.r p.t p.s₂.disk.data.pos).and
    ((eventually_ge_atTop p.m).and (eventually_ge_atTop 58)))).exists
  obtain ⟨m,u,w,e,w',e'⟩ := choose_cube j (by omega)
  obtain ⟨_,_,_,q₁⟩ := ready.calibrate hl ht pay (a.trans u) (by omega)
  obtain ⟨D,pr⟩ := Forest.prices p.low
  obtain ⟨C₀,r₂⟩ := (hj _ w e).anchor (by omega) (t _ w e).1
  obtain ⟨E,r₃⟩ := (hj _ w' e').anchor (by omega) (t _ w' e').1
  obtain ⟨K₀,r₄⟩ := q₁ D pr
  refine ⟨m,D,C₀,E,K₀,pr,along,?_⟩
  filter_upwards [r₂,r₃,r₄] with B x y z n using ⟨x n,y n,z n⟩

lemma Along.upper (r : Along p Q) (g : p.B ≤ F) (n : ℕ) (M : Shape) :
    ∃ x, PathLog p Q M F n x := by
  obtain ⟨z,W,m,e,_,run,q,_⟩ := r n M F g
  obtain ⟨u,_,bal,_,_,_,get⟩ := run
  obtain ⟨I,J,T,plan,_⟩ := get n le_rfl
  exact ⟨u.offset,z,u,I,J,T,m,e,rfl,q,bal,⟨plan⟩⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
