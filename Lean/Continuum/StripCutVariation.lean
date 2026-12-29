import StripCutCharged
/-! Normalized polynomial densities converge in L¹ at each fixed mesh. The majorant depends on the mesh and the level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

def polyLaw (β : ℝ) (k : ℤ) (j : ℕ) (U : Field N) :=
  charge β j k.natAbs U / (Bridge.Chart.signedSum β k.natAbs j N : ℂ)

def fullLaw (β : ℝ) (k : ℤ) (U : Field N) :=
  density β (k.natAbs : ℤ) U / ((Torus.Z N β k).re : ℂ)

def variation (β : ℝ) (k : ℤ) (N : Shape) (j : ℕ) :=
  ∫ U : Field N, ‖polyLaw β k j U - fullLaw β k U‖ ∂prior N

lemma poly_cont (β : ℝ) (k : ℤ) (j : ℕ) :
    Continuous (polyLaw (N := N) β k j) :=
  ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
    (dirac_continuous.matrix_det.pow _)).div_const _

lemma full_cont (β : ℝ) (k : ℤ) :
    Continuous (fullLaw (N := N) β k) := (density_continuous _ _).div_const _

lemma law_point (p : 0 ≤ β) (k : ℤ) (U : Field N) :
    Tendsto (fun j => polyLaw β k j U) atTop (𝓝 (fullLaw β k U)) := by
  have v : Tendsto (fun j => charge β j k.natAbs U) atTop (𝓝 (density β (k.natAbs : ℤ) U)) := by
    simp only [density,determinant,Int.natAbs_natCast,charge]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (polynomial_limit β U)).mul_const _
  exact v.div (Complex.continuous_ofReal.continuousAt.tendsto.comp (signed_limit p k N))
    (Complex.ofReal_ne_zero.mpr (strict_trace N p k).2.ne')

theorem variation_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) :
    Tendsto (variation β k N) atTop (𝓝 0) := by
  let c := (Torus.Z N β k).re/2
  have h : 0 < c := half_pos (strict_trace N p k).2
  have e : c < (Torus.Z N β k).re := half_lt_self (strict_trace N p k).2
  let B := fun U : Field N => ‖(dirac U).det ^ k.natAbs‖ / c + ‖fullLaw β k U‖
  have b : Continuous B := ((dirac_continuous.matrix_det.pow _).norm.div_const c).add
    (full_cont _ _).norm
  have r : Tendsto (variation β k N) atTop (𝓝 (∫ _ : Field N, (0:ℝ) ∂prior N)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := B)
    · exact .of_forall fun j => ((poly_cont _ _ j).sub (full_cont _ _)).norm.aestronglyMeasurable
    · filter_upwards [(signed_limit p k N).eventually (lt_mem_nhds e)] with j r
      filter_upwards with U
      rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [polyLaw,charge,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (h.trans r),norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (polynomial_pos p _ _)]
      exact (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p _ _)) (h.trans r).le).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) h r.le)
    · exact b.integrable_of_hasCompactSupport (.of_compactSpace _)
    filter_upwards with U
    simpa using ((law_point p k U).sub_const (fullLaw β k U)).norm
  simpa using r

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
