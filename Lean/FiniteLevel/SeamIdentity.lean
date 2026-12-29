import SeamOrbit
/-!
# The mean reflection form of adjacent layers equals four times the signed variance
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

def variance (N : Shape) (β : ℝ) (k : ℤ) :=
  (probe β k 1 (total N β k * total N β k)).re

lemma cross_sum (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ t, (probe β k 1 (total N β k * mirror cut (pair cut β k t))).re =
      (2*(N cut.axis).val:ℝ) * variance N β k := by
  rw [← Complex.re_sum,← map_sum,← mul_sum,← map_sum,all_pairs,map_smul,fixed,
    mul_smul_comm,map_smul,Complex.real_smul,Complex.re_ofReal_mul,variance]

lemma base_cross (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    (probe β k 1 (total N β k * mirror cut (pair cut β k 0))).re = 2 * variance N β k := by
  have h := cross_sum cut β k
  simp only [shift_cross cut _ β k,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (by positivity : ((N cut.axis).val:ℝ) ≠ 0))
    (h.trans (by ring))

theorem identity (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ t, form cut β k (pair cut β k t) = 4*(N cut.axis).val * variance N β k := by
  simp only [form,shift_form]
  rw [← Complex.re_sum,← map_sum,← sum_mul,double_cover,smul_mul_assoc,map_smul,
    Complex.real_smul,Complex.re_ofReal_mul,base_cross]
  ring

#print axioms cross_sum
#print axioms base_cross
#print axioms identity

end Seam

end YMCS.Marked.FiniteLevel.Flow
