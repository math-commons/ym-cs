import CloverShellChargeShort
/-! Remove the polynomial approximation for real measurable probes, including both signs of the determinant exponent. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

def readout (β : ℝ) (k : ℤ) (N : Shape) (f : Probe) :=
  ‖expectation β k (fun U : Field N => (f.f (input U) : ℂ))‖

lemma measurable_raw (β : ℝ) (l j : ℕ) (N : Shape) (f : Probe) :
    Measurable (fun U : Field N => Plane.charge β j l U * (f.f (input U) : ℂ)) :=
  ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
    (dirac_continuous.matrix_det.pow l)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (query N f).meas)

lemma marked_limit (p : 0 ≤ β) (l : ℕ) (N : Shape) (f : Probe) :
    Tendsto (fun j => rawZ β l j N f) atTop
      (𝓝 (∫ U : Field N, density β (l:ℤ) U * (f.f (input U) : ℂ) ∂prior N)) := by
  unfold rawZ
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ l‖)
  · exact fun j => (measurable_raw _ _ _ _ _).aestronglyMeasurable
  · exact (dirac_continuous.matrix_det.pow l).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (f.hi _)).trans ?_
    rw [Plane.charge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos p j U).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p j U)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,Plane.charge]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _

lemma entry_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) (f : Probe) :
    Tendsto (fun j => entry β k.natAbs j N f) atTop (𝓝 (readout β k N f)) := by
  obtain ⟨_,w⟩ := strict_trace N p k
  have q : ‖Z N β k‖ = (Z N β k).re := by
    conv => lhs; rw [(partition_lower p N k).1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w]
  rw [readout,expectation,norm_div,q]
  have y := (marked_limit p k.natAbs N f).norm.div (signed_limit p k N) w.ne'
  by_cases g : k < 0
  · have e : (∫ U : Field N, density β k U * (f.f (input U) : ℂ) ∂prior N) =
        conj (∫ U : Field N, density β (k.natAbs:ℤ) U * (f.f (input U) : ℂ) ∂prior N) := by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp only [density,determinant,if_pos g,if_neg (not_lt.mpr (Int.natCast_nonneg k.natAbs)),
        Int.natAbs_natCast,map_mul,map_pow,Complex.conj_ofReal]
      rfl
    rw [e,Complex.norm_conj]
    exact y
  rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt g)] at y
  exact y

end Unpaired

end YMCS.Marked.Shell
end
