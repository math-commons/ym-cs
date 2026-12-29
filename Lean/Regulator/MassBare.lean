import MassVolume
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

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

lemma Anchor.zero {C : ℝ} {x : ℕ → ℝ} (h : Anchor p M B n C x) : x 0 = 0 := by
  obtain ⟨⟨_,u,_,_,_,_,_,e,_⟩,_⟩ := h
  rw [e,u.offset_eq]
  simp

lemma Stopped.initial {x y : ℝ} (h : Stopped p M F 0 x y) :
    x = 0 ∧ y = (Laws.start M F k).mass := by
  obtain ⟨z,u,I,J,T,plan,t,q,_,_,_,_,_,_,a,b⟩ := h
  refine ⟨by rw [a,u.offset_eq]; simp,?_⟩
  cases plan
  rw [← t,← q]
  exact b

def BareMass (k : ℤ) :=
  ∃ R : ℝ, ∀ a V : ℝ, 0 < a → 0 < V → ∃ A : ℝ,
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      (Laws.start M F k).mass / (Z M F k).re ≤ exp (A + R * (count M/F^3) * F)

/-- At zero prefix length the three scalar offsets vanish identically.
The bound controls dependence on the physical volume, but still grows
exponentially in the bare inverse coupling. -/
theorem PhysicalReduction.bare (s : PhysicalReduction l τ k) : BareMass k := by
  obtain ⟨p,m,D,C,E,K,_,q⟩ := s
  refine ⟨p.rate D,?_⟩
  intro a V ha hv
  obtain ⟨T,_,u⟩ := q a V ha hv
  refine ⟨p.base + allowance m V (T*l.val) C E K,?_⟩
  filter_upwards [u] with F g M t
  obtain ⟨j,B,_,_,_,_,run⟩ := g M t
  obtain ⟨⟨x,y,r⟩,⟨d,f⟩,⟨h,i⟩,pay⟩ := run 0
  have e := pay x y d h r f i
  obtain ⟨b,w⟩ := r.1.initial
  simpa only [relativeMass,inputGrid,Function.iterate_zero_apply,pow_zero,mul_one,
    w,remainder,b,f.zero,i.zero,mul_zero,sub_zero,add_zero] using e

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
