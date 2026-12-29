import SignedFiveReadCurve
import SignedFiveCurveJet
import SignedFiveCellCount
import SignedFiveSampleLimit
/-! The diagonal rectangular-minus-cubic reading needs five derivatives. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

theorem diag_bound (k : ℤ) (l : L ∈ sizes) :
    BetaBound (approach thermalNode L) id 4 (diagCurve k) := by
  obtain ⟨V,u,r₀⟩ := pays_both L
  obtain ⟨B,p,g⟩ := cell_census k l 6
  obtain ⟨C,v,e⟩ := cell_census k (L:=fun _ => 1) (fun _ => zero_lt_one) 6
  refine ⟨V,scaleFee 5 1 (derivBill B 5 + derivBill C 5),zero_le_one.trans u,?_⟩
  filter_upwards [r₀,wide_eventually l,ref_wide L,g,(ref_grid_limit L).eventually e]
    with q y a z m₀ n₀
  have t₁ := mean_jet (fun _ => cell_pos) p a y.1 m₀ (h:=5) le_rfl 0 (diag 0)
  have t₂ := mean_jet (fun _ => cell_pos) v z y.2 n₀ (h:=5) le_rfl 0 (diag 0)
  have c₁ := (t₁.sub t₂).physical (scale_ge q u)
    (add_nonneg (deriv_pos p _) (deriv_pos v _)) 1
  simp only [pow_one] at c₁
  exact c₁

end YMCS.Marked.Shell.LocalPhase
end
