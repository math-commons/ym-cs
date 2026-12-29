import LoopTimeTowerClover
/-!
# Wilson limits on an arbitrary ultrafilter and compatibility of the equal-time law
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable {I : Type} {G : Grid I} {U : Ultrafilter I}

lemma bounded_limit {Y : I → ℂ} {B : ℝ} (h : ∀ᶠ i in (U : Filter I), ‖Y i‖ ≤ B) :
    ∃ y, Tendsto Y U (𝓝 y) := by
  have p : Metric.closedBall (0:ℂ) B ∈ U.map Y := by
    change ∀ᶠ i in (U : Filter I), Y i ∈ Metric.closedBall (0:ℂ) B
    simpa only [Metric.mem_closedBall,dist_zero_right] using h
  obtain ⟨y,_,u⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ p
  rw [Ultrafilter.coe_map] at u
  exact ⟨y,u⟩

lemma limit_exists (d : G.Grows U) (l : ℕ) : ∃ S, G.HasLimit U l S := by
  choose S h using fun w => bounded_limit (U:=U) ((Grid.thermal_le d l).mono fun _ e => e w)
  exact ⟨S,d,h⟩

def EqualTime (G : Grid I) (l : ℕ) (f : Filter I) (Q : ProbabilityMeasure TraceBox) :=
  ∀ g : TraceBox → ℂ, Continuous g →
    Tendsto (fun i => expectation (G.beta i) l (fun A => g (profile (G.loops i) A)))
      f (𝓝 (∫ x, g x ∂(Q : Measure TraceBox)))

theorem equal_time (d : G.Grows U) (l : ℕ) : ∃ Q, EqualTime G l U Q := by
  let Good (i : I) := EvenBox (G.box i) ∧ 1 ≤ G.beta i
  have e : ∀ᶠ i in (U : Filter I), Good i := d.even.and d.thermal
  obtain ⟨i,p⟩ := e.exists
  obtain ⟨Q₀,_⟩ := joint (G.loops i) l (G.beta i) p.1 p.2
  have one (j : I) : ∃ q : ProbabilityMeasure TraceBox, Good j →
      ∀ g : TraceBox → ℂ, Continuous g →
      expectation (G.beta j) l (fun A => g (profile (G.loops j) A)) =
        ∫ x, g x ∂(q : Measure TraceBox) := by
    by_cases h : Good j
    · obtain ⟨q,y⟩ := joint (G.loops j) l (G.beta j) h.1 h.2
      exact ⟨q,fun _ => y⟩
    exact ⟨Q₀,fun k => (h k).elim⟩
  choose ν formula using one
  have w := (U.map ν).le_nhds_lim
  rw [Ultrafilter.coe_map] at w
  refine ⟨(U.map ν).lim,fun g c => ?_⟩
  have t : Tendsto ν U (𝓝 (U.map ν).lim) := w
  have r := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp t
    (BoundedContinuousFunction.mkOfCompact ⟨g,c⟩)
  exact r.congr' (e.mono fun j h => (formula j h g c).symm)

end Bath

#print axioms Bath.bounded_limit
#print axioms Bath.limit_exists
#print axioms Bath.equal_time

end YMCS.Torus.WilsonLoop.Time
