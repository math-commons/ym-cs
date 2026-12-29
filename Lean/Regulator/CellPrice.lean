import CellProbe
import CellPanel
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart Vacuum.Forest
variable {N D : Shape} {β : ℝ} {K : ℤ} {m : ℕ} {f : Test N} {g : Test D}
    {x : Site N} {y : Site D}

theorem twin_prices (p : Tall (2*m+1) N) (z : Twin x y m f g) (w : 2*m < r) :
    ∃ u : Probe, (∀ d, block r d u) ∧ raw β K j f = price β K j N u ∧
      raw β K j g = price β K j D u := by
  refine ⟨common x m f,contained x f w,?_,?_⟩
  · refine Rigid.slide_raw (offset x m) _ _ fun U => z.first _ U ?_
    exact matched p x x U
  · refine Rigid.slide_raw (offset y m) _ _ fun V => z.equal _ V ?_
    exact matched p x y V

theorem positive (p : 0 ≤ β) (K : ℤ) (j : ℕ) (N : Shape) :
    0 < price β K j N .empty := by
  letI := Laws.prior_open N
  have h : paired β K (1 : Field N) ≠ 0 := (Laws.nonzero N β K).2.2.ne'
  have u : regulated β j K (1 : Field N) ≠ 0 :=
    mul_ne_zero (polynomial_pos p j _).ne' (right_ne_zero_of_mul h)
  simp only [price,raw,query,Mask.empty,mul_one]
  exact integral_pos_of_integrable_nonneg_nonzero (regulated_cont _ _ _)
    ((regulated_cont _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (regulated_nonneg p j K) u

end Chart

end Bridge

end
end YMCS.Torus
