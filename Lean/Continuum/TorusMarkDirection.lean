import TorusMarkBalance
import TorusMarkAverage
/-! Cyclic symmetry cancels the direction-dependent term on the reference cube. -/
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
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

def axial (N : Shape) (k : ℤ) (β : ℝ) :=
  (target β k (diag 0) (0 : Site N)).re

def strain (N : Shape) (k : ℤ) (β : ℝ) :=
  (Fintype.card (Site N):ℝ) * ((diagSum N k β).re - 3 * axial N k β)

theorem cube_strain (m : ℕ+) (k : ℤ) (β : ℝ) : strain (cube m) k β = 0 := by
  have f (i : Axis) : target β k (diag i) (0 : Site (cube m)) = center β k m (diag 0) := by
    change center β k m (diag i) = _
    fin_cases i
    · rfl
    · exact (center_cycle β k m 0).symm
    · exact ((center_cycle β k m 0).trans (center_cycle β k m 1)).symm
  simp only [strain,diagSum,axial,f,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  simp [Complex.mul_re]

lemma oriented (N : Shape) (k : ℤ) (β : ℝ) :
    3 * Fintype.card (Site N) * axial N k β + strain N k β + cost N k β =
      -2 * β * slope N k β := by
  rw [← trace_balance,strain]
  ring

lemma box_vol (r : Mesh 1) :
    ∏ j, lengths r j = (Fintype.card (Site r.sides):ℝ) * r.a^3 := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
  rw [f,Nat.cast_prod]
  simp only [lengths,prod_mul_distrib,prod_const,card_univ,Axis,Fintype.card_fin,mul_comm]

lemma cube_vol (r : Mesh 1) :
    volumeRatio r * Fintype.card (Site (cube r.ref)) = (Fintype.card (Site r.sides):ℝ) := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
  have h : Fintype.card (Site (cube r.ref)) = r.ref.val ^ 3 := by
    rw [f]
    simp [cube,Axis]
  have p := r.pos
  have b : 0 < (r.ref.val:ℝ) := by exact_mod_cast r.ref.property
  rw [volumeRatio,box_vol,h,Nat.cast_pow]
  field_simp

end YMCS.Marked.Stencil
end
