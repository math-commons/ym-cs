import LinkSlopes
/-! The two partials of one last-link mismatch supply both the direct
and the mixed block in the Schur calculation. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation

variable {b : ℝ} {T : Series (Letter l M)}

def column (e : AngleSlot M) (i : Slot l M) (u : Vars M) :=
  mixedColumn B e u i.1 i.2

def inverseEntry (i j : Slot l M) (u : Vars M) :=
  susceptibility B u (Slice.pulse j.1 j.2) i.1 i.2

variable (old : Solved τ (fine l M) β D A)
include old

lemma link_low (e c : AngleSlot M) (a : Reads b e T) :
    Complex.ofRealCLM ∘ immediate B e c =ᶠ[𝓝 0]
      twiceAt τ b T e (.inr c) ∘ atStationary B := by
  have f := direct_slope old e a _ _ (low_code c)
  filter_upwards [(station_tends B).eventually ((regular_energy old).eventually (by simp)),
    (station_tends B).eventually f] with u d h
  rw [slope d,inner_zero_right,add_zero] at h
  exact h

lemma link_high (e : AngleSlot M) (i : Slot l M) (a : Reads b e T) :
    Complex.ofRealCLM ∘ column B e i =ᶠ[𝓝 0]
      twiceAt τ b T e (.inl i) ∘ atStationary B := by
  have f := direct_slope old e a _ _ (high_code i)
  filter_upwards [(station_tends B).eventually ((regular_energy old).eventually (by simp)),
    (station_tends B).eventually f] with u d h
  rw [slope d,test_axis,Reduced.low,show ((0 : Space M),(0 : Space2 l M)) = 0 by rfl,map_zero,_root_.zero_apply,zero_add] at h
  exact h

omit old in
lemma contract_columns (e c : AngleSlot M) (u : Vars M) :
    inner ℝ (mixedColumn B e u) (susceptibility B u (mixedColumn B c u)) =
      ∑ i, column B e i u * ∑ j, inverseEntry B i j u * column B c j u := by
  let x := mixedColumn B e u
  let y := susceptibility B u (mixedColumn B c u)
  have g : (∑ a, ∑ j, y j a • Slice.pulse j a : Space2 l M) = y :=
    superpose (fun j => y j.1 j.2)
  change inner ℝ x y = _
  conv_lhs => rw [← g]
  simp only [inner_sum,real_inner_smul_right]
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  rw [mul_comm,show inner ℝ x (Slice.pulse j a) = x j a from test_axis x (j,a)]
  exact congrArg (_ * ·) (apply_op (j,a) (susceptibility B u).toLinearMap (mixedColumn B c u))

theorem local_formula (ht : 0 < τ)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output) (e c : AngleSlot M) :
    entry B e c =ᶠ[𝓝 0] fun u => immediate B e c u -
      ∑ i, column B e i u * ∑ j, inverseEntry B i j u * column B c j u := by
  filter_upwards [physical_entry B old ht ok e c] with u h
  rw [h,contract_columns]

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
