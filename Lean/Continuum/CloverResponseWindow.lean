import CloverResponseCurvature
/-! A uniform bound on a shrinking sequence of curvature windows suffices for pointwise convergence of the subtracted energy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def Window (k : ℤ) (L : Period) :=
  ∃ u C : ℕ → ℝ, (∀ j, 1 < u j) ∧ (∀ j, 0 ≤ C j) ∧
    Tendsto (fun j => C j * (u j - 1)) atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ᶠ r in approach (thermalNode (R:=1)) L,
      ∀ t ∈ Set.Ioo 1 (u j), |bend r k t| ≤ C j

theorem smooth_of_window (h : Window k L) : SmoothDrive k L := by
  obtain ⟨u,C,p,q,b,t⟩ := h
  exact ⟨u,_,p,b,t.mono fun j w => w.mono fun r d => secant_dist r k (p j) (q j) d⟩

theorem window_of_bound {δ C : ℝ} (p : 0 < δ) (q : 0 ≤ C)
    (h : ∀ᶠ r in approach (thermalNode (R:=1)) L,
      ∀ t ∈ Set.Ioo 1 (1+δ), |bend r k t| ≤ C) :
    Window k L := by
  let u := fun j : ℕ => 1 + δ * (1 / ((j:ℝ)+1))
  refine ⟨u,fun _ => C,fun j => lt_add_of_pos_right _ (by positivity),fun _ => q,?_,?_⟩
  · simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ).const_mul C
  refine .of_forall fun j => h.mono fun r b t d => b t ⟨d.1,d.2.trans_le ?_⟩
  exact add_le_add le_rfl (mul_le_of_le_one_right p.le
    ((div_le_one (by positivity)).mpr (by simp)))

theorem first_of_window (h : ∀ L ∈ sizes, Window k L)
    (j : ∀ L ∈ sizes, ∃ z, Tendsto (remainder k) (approach thermalNode L) (𝓝 z)) :
    FirstEstimate k :=
  first_from_slope (fun L p => smooth_of_window (h L p)) j

end YMCS.Marked.Replicas
end
