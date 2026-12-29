import BallWilson
import CubicRay
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open YMCS.Degrees YMCS.MeanSeries YMCS.AbsoluteSeries

/-- Data on the inscribed link ball only. The constants in the
radius conversion may be absorbed into the series price. -/
def InnerSeries (M : Shape) (B S D : ℝ) :=
  ∃ (J : Type) (x : ℝ) (u : J → ℝ) (P : YMCS.AbsoluteSeries.A (J →₀ ℕ)),
    |x| ≤ 1 ∧ B*x^2 ≤ 1 ∧ (∀ j, |u j| ≤ 1) ∧ ‖P‖ ≤ D*count M ∧
    ray u P 0 = 0 ∧ ray u (degreePart 1 P) 1 = 0 ∧ S = (ray u P x).re

theorem InnerSeries.upper (g : InnerSeries M B S D) (h : 0 ≤ B) :
    B*S ≤ D*count M := by
  obtain ⟨J,x,u,P,l,m,a,b,y,z,rfl⟩ := g
  rw [beginning u a P l,split_ray u a P 1 l,part_ray,y,z,mul_zero,zero_add,zero_add]
  have q := (Complex.re_le_norm _).trans (ray_bound u a P 2 l)
  rw [sq_abs] at q
  exact (mul_le_mul_of_nonneg_left q h).trans (by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) m).trans b)

def detFactor (j : Bool) (k : ℤ) (U : Field M) :=
  if j then ‖determinant k U / determinant k (1:Field M)‖^2 else 1

variable {η : ℝ}

theorem detFactor.logarithm (w : WilsonFree.Window r K ρ η) (k : ℤ)
    {U : Field M} (h : Small η U) (j : Bool) :
    ∃ z : ℝ, detFactor j k U = exp z ∧ |z| ≤ |detPrice k r K ρ| * count M := by
  obtain ⟨z,a,b⟩ := det_ratio w k h
  cases j
  · exact ⟨0,by simp [detFactor],by rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (count_pos M).le⟩
  · exact ⟨z,a,b.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (count_pos M).le)⟩

end
end YMCS.Torus.Vacuum.Forest
