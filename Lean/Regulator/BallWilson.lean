import LinkBallMass
import CompactWilson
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

open WilsonFree YMCS.SpatialCost YMCS.Evaluation
variable {η : ℝ}

def detPrice (k : ℤ) (r K ρ : ℝ) := 2*((k.natAbs:ℝ)*8*size r K ρ)

/-- The actual paired Wilson ratio on the common chart. This uses
the existing rooted log theorem for the lifted Wilson disk. -/
theorem det_ratio (w : WilsonFree.Window r K ρ η) (k : ℤ)
    {U : Field M} (h : Small η U) :
    ∃ z : ℝ, ‖determinant k U / determinant k (1:Field M)‖^2 = exp z ∧
      |z| ≤ detPrice k r K ρ * count M := by
  obtain ⟨G,g⟩ := WilsonFree.rooted w.disk M k
  have p : Small η (1:Field M) := small_one w.pos
  let e := localValue w G p h
  have a := physical_exp w g p h
  let D := (k.natAbs:ℝ)*8*size r K ρ
  have b (x : Site M) : ‖e x‖ ≤ D :=
    (contract _ _).trans ((boundNorm _ _).trans (g.cost x))
  refine ⟨2*(∑ x, e x).re,?_,?_⟩
  · rw [← a,Complex.norm_exp,sq,← exp_add,two_mul]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have v : ‖∑ x, e x‖ ≤ ∑ _ : Site M, D :=
      (norm_sum_le _ _).trans (sum_le_sum fun x _ => b x)
    rw [sum_const,card_univ,nsmul_eq_mul] at v
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans v)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    change 2*(count M*D) = 2*D*count M
    ring

end
end YMCS.Torus.Vacuum.Forest
