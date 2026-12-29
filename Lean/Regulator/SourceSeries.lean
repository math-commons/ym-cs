import SourceMonomial

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}


theorem test_sum {u : Slot l M → ℝ} (h : ∀ i, |u i| ≤ 1) (t : ℝ) :
    HasSum (summand G t u) (test G t u h) := by
  have b (i : RootIndex l M) :=
    ((YMCS.Evaluation.converges (unitPoint u h) (G i)).hasSum.mul_left (↑(t^surplus i):ℂ)⁻¹)
  have a : Summable (summand G t u) := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun i => (b i).summable.norm,(hasSum_fintype _).summable⟩
  refine (show ∑' p, summand G t u p = test G t u h from ?_) ▸ a.hasSum
  rw [a.tsum_prod,tsum_fintype]
  exact sum_congr rfl fun i _ => (b i).tsum_eq

theorem source_exponent [LinearOrder (Free l M)] (b : Anchored s C G) (a : Tuning s C P)
    (X : Modes l M) (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t) :
    YMCS.PatchLaw.exponent (vertices s G) P univ (fun _ => 1) X =
      test G P.t (atSource s P X) (atSource_small s P X hx a) := by
  let T : Set (RootIndex l M × (Slot l M →₀ ℕ)) := {d | surplus d.1 < deg d.2}
  have j : Function.support (summand G P.t (atSource s P X)) ⊆ T := by
    intro d hd
    by_contra t
    change ¬ surplus d.1 < deg d.2 at t
    exact hd (by simp [summand,b.starts d.1 d.2 (not_lt.mp t)])
  have d := (hasSum_subtype_iff_of_support_subset j).mpr
    (test_sum G (atSource_small s P X hx a) P.t)
  rw [← d.tsum_eq,YMCS.PatchLaw.exponent]
  refine tsum_congr fun k => ?_
  rw [if_pos (subset_univ _),one_mul]
  exact source_term s G P X hx k

variable {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

theorem reads_regulator [LinearOrder (Free l M)] (b : Represents s W β k (allowed s) G)
    (a : Tuning s (dataPrice s τ k (allowed s)) P) (t : OutputUnits β l P.t) :
    Reads (vertices s G) P W (density β k) (fun _ => 1) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') b.regular,?_⟩
  intro X hx
  rw [source_exponent s G b.bound a X hx,b.exact_value _ P.tp t]
  rw [show s.σ * allowed s = scaleHigh s from rfl,atSource_back]


end
end YMCS.Torus.Vacuum.Slice
