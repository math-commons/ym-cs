import TorusMarkExcess
/-! One exceptional set controls every placement and every list of labels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}

theorem union_le (β : ℝ) (k : ℤ) (N : Shape) (s : ℝ) :
    absolute β k (outside N s) ≤ ∑ e : Site N × Axis, absolute β k (excess e s) := by
  classical
  let f := fun U : Field N => ‖density β k U‖
  have b : Integrable f (prior N) := (density_integrable _ _).norm
  have i (e : Site N × Axis) (_ : e ∈ univ) :=
    b.indicator (measurable_excess e s)
  rw [absolute,← integral_indicator (outside_meas N s)]
  refine (integral_mono (b.indicator (outside_meas N s)) (integrable_finsetSum _ i)
    (fun U => ?_)).trans_eq ?_
  · have t (e : Site N × Axis) (_ : e ∈ univ) : 0 ≤ (excess e s).indicator f U :=
      Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases h : U ∈ outside N s
    · rw [Set.indicator_of_mem h]
      obtain ⟨e,g⟩ := Set.mem_iUnion.mp h
      exact (Set.indicator_of_mem g f).symm.le.trans (single_le_sum t (mem_univ e))
    rw [Set.indicator_of_notMem h]
    exact sum_nonneg t
  rw [integral_finsetSum _ i]
  exact sum_congr rfl fun e _ => integral_indicator (measurable_excess e s)

theorem thin_union (v : Thin k m c s) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N →
      absolute β k (outside N s) ≤
        Fintype.card (Site N × Axis) * (Real.exp (-(c*β)) * majorant N β k) := by
  filter_upwards [v,eventually_ge_atTop 0] with β t b N h
  refine (union_le β k N s).trans ?_
  have w := sum_le_sum (s:=univ) fun e _ => per_face b k e (Real.exp_pos _).le
    (t N h e).1 (t N h e).2
  simpa only [sum_const,card_univ,nsmul_eq_mul] using w

end YMCS.Marked.Stencil
end
