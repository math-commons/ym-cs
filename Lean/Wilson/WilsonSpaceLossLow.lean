import WilsonSpaceLossUpper
/-!
# A sufficiently local test transmits every bounded momentum
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


lemma short_phase (χ : AddChar (Plane.Base N) ℂ) {R δ : ℝ} (d : 0 < δ)
    (r : momentum χ ≤ R) {y : Plane.Base N} (v : chart N y ∈ arc δ ×ˢ arc δ) :
    phase χ y ≤ 2 * (δ * R) := by
  obtain ⟨m,n,rfl,f,g⟩ := short_axes v
  obtain ⟨p,q⟩ := max_le_iff.mp r
  rw [offset,two_mul]
  refine (phase_add χ _ _).trans (add_le_add ((phase_zsmul χ _ _).trans ?_)
    ((phase_zsmul χ _ _).trans ?_))
  · refine (mul_le_mul_of_nonneg_right f (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left p d.le
  refine (mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left q d.le

theorem Bump.low {R ε : ℝ} (g : 0 < R) (e : 0 < ε) :
    ∃ f : Bump, 0 < f.mass ∧ ∀ N : Shape, ∀ χ : AddChar (Plane.Base N) ℂ,
      momentum χ ≤ R → f.total N * (1-ε) ≤ ‖f.coeff χ‖ := by
  let δ := (ε/2)/R
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨f,p,z⟩ := Bump.near (prod_mem_nhds (arc_nhds d) (arc_nhds d))
  refine ⟨f,p,?_⟩
  intro N χ r
  have l : f.total N - (f.coeff χ).re ≤ f.total N * ε := by
    rw [f.coeff_real,total,sum_mul]
    apply sum_le_sum
    intro y _
    by_cases h : chart N y ∈ arc δ ×ˢ arc δ
    · have b := short_phase χ d r h
      rw [show δ*R=ε/2 from div_mul_cancel₀ _ g.ne',show 2*(ε/2)=ε by ring] at b
      exact mul_le_mul_of_nonneg_left ((phase_cost _ _).2.trans b) (f.price_nonneg N _)
    simp [price,z _ h]
  exact le_trans (by linarith only [l]) (Complex.re_le_norm _)

#print axioms short_phase
#print axioms Bump.low
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
