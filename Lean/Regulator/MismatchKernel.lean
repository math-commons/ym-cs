import PartialDiameter
import SlotFrame
/-! The cost of a single actual link, including the change of scale
between its absolute-series variables and its physical coordinates. -/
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

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}

lemma pull_atom (v : Fin p → Letter l M) (a : Reads b (e,0) T) :
    (iteratedFDeriv ℝ p (cost l e) 0 (fun i => atomAt l M (v i)) : ℂ) =
      (b⁻¹:ℝ)^p • markedAt T v := by
  let L := rescaleChart l M b
  have d : Complex.ofRealCLM ∘ cost l e =ᶠ[𝓝 0] evaluateReal T ∘ L := a.symm
  have h := DFunLike.congr_fun (d.iteratedFDeriv ℝ p).self_of_nhds
    (fun i => atomAt l M (v i))
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
    ((cost_reg e).of_le (by simp : (p : WithTop ℕ∞) ≤ ω)) le_rfl,
    Mixed.right ((zero_regular T).of_le (by simp))] at h
  refine h.trans ?_
  have s (y : Letter l M) : L (atomAt l M y) = b⁻¹ • spike y := by
    change b⁻¹ • code l M (atomAt l M y) = _
    rw [atom_code]
    rfl
  simp only [s]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => b⁻¹) (fun i => spike (v i)),
    prod_const,card_univ,Fintype.card_fin]
  rfl

theorem mismatch_decay (l : ℕ+) (p : ℕ) (hr : 0 < r) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {M : Shape} (e : Site M × Axis) (v : Fin p → Letter l M),
    |iteratedFDeriv ℝ p (cost l e) 0 (fun i => atomAt l M (v i))| ≤
      V * exp (-r * diam (scene (marks l M) (Slice.corner l M e.1) v)) := by
  let a : ℝ := 1/6656/l.val
  have ha : 0 < a := by unfold a; positivity
  have fit : (l.val:ℝ)*a ≤ 1/6656 := by
    unfold a
    rw [mul_comm,div_mul_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)]
  obtain ⟨b,hb,Y,f⟩ := ScoreRows.recipe ha
  have h := hr.le.trans (base_le p hr.le)
  have z := bill_pos p
  refine ⟨b⁻¹^p * (bill p * mismatchPrice l (rate r p) a),
    by unfold mismatchPrice; positivity,?_⟩
  intro M e v
  obtain ⟨N,q,u⟩ := mismatch_rows (M := M) h f ha.le fit
  have d : Reads b (e,0) (N e) := series_read hb _ (fun w hw => u w hw e)
  rw [← Real.norm_eq_abs,← Complex.norm_real,pull_atom v d,norm_smul,norm_pow,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((marked_decay (N e) (marks l M) (Slice.corner l M e.1)
    hr.le v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q e) z.le)
    (exp_pos _).le)) (by positivity)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
