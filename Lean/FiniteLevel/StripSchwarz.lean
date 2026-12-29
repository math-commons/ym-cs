import StripReadings
/-!
# Unequal-length Schwarz inequality before removing the polynomial regulator
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

set_option maxHeartbeats 850000 in
theorem polynomial (v : 0 ≤ β) (j l a b r s : ℕ)
    (f : S → Mask (Port a b r)) (z : S → ℂ)
    (g : R → Mask (Port a b s)) (w : R → ℂ) :
    ‖couple (count a b r s) β j l (mixture f z) (mixture g w)‖^2 ≤
      (normEntry (count a b r r) β j l (mixture f z)).re *
      (normEntry (count a b s s) β j l (mixture g w)).re := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N:=D) v j h)
  erw [← coupled (N:=rect a b r s) (F:=F) (j:=j) (count a b r s) (p:=v) (h:=h) T f z g w,
    ← LengthChange.norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z,
    ← LengthChange.norm_eq (N:=rect a b s s) (F:=F) (j:=j) (count a b s s) (p:=v) (h:=h) T g w]
  exact LengthChange.gram_bound _ _

def unscaled (e : (N 2).val = r+1+s+1) (β : ℝ) (l : ℕ)
    (f : Interior N r → ℂ) (g : Interior N s → ℂ) :=
  ∫ U, density β l U * f (front e U) * conj (g (back e U)) ∂prior N

theorem remove (v : 0 ≤ β) (l : ℕ) (e : (N 2).val = r+1+s+1)
    {f : Interior N r → ℂ} {g : Interior N s → ℂ}
    (p : Continuous f) (q : Continuous g) :
    Tendsto (fun j => couple e β j l f g) atTop (𝓝 (unscaled e β l f g)) := by
  obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn p.continuousOn
  obtain ⟨C,u⟩ := isCompact_univ.exists_bound_of_continuousOn q.continuousOn
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Torus.Field N => ‖(dirac U).det ^ l‖ * B * C)
  · intro j
    have y : Continuous (charge (N:=N) β j l) :=
      ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow l))
    exact ((y.measurable.mul (p.measurable.comp (front_meas e))).mul
      (Complex.continuous_conj.measurable.comp (q.measurable.comp (back_meas e)))).aestronglyMeasurable
  · exact (((dirac_continuous.matrix_det.pow l).norm.mul_const B).mul_const C
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [charge,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos v _ U).le]
    have d := h (front e U) (Set.mem_univ _)
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
      d (norm_nonneg _) (norm_nonneg _)) (u _ (Set.mem_univ _)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans d))
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _).mul_const _

#print axioms polynomial
#print axioms remove

end YMCS.Marked.FiniteLevel.Flow.Strips
