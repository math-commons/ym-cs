import CloverResponseRefresh
/-! Exact integration over an arbitrary region in the normalized Haar prior. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def patch (S : Set (Site N)) (f : Field N → ℂ) (U : Field N) :=
  ∫ V, f (refresh S U V) ∂prior N

lemma patch_detached (S : Set (Site N)) (f : Field N → ℂ) :
    Detached S (patch S f) := by
  intro U V
  simp only [patch,refreshed]

lemma patch_cont (S : Set (Site N)) (b : Continuous f) : Continuous (patch S f) := by
  have v := continuous_parametric_integral_of_continuous (μ:=prior N)
    (f:=fun U V => f (refresh S U V)) (b.comp (refresh_cont S))
    (isCompact_univ (X:=Field N))
  rw [Measure.restrict_univ] at v
  exact v

lemma cont_int (b : Continuous f) : Integrable f (prior N) :=
  b.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem patch_integral (S : Set (Site N)) (b : Continuous f) :
    (∫ U, f U ∂prior N) = ∫ U, patch S f U ∂prior N := by
  let μ := prior N
  let R := fun p : Field N × Field N => refresh S p.1 p.2
  have i : Integrable (fun p => f (R p)) (μ.prod μ) :=
    (b.comp (refresh_cont S)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have m : MeasurePreserving R (μ.prod μ) μ := refresh_law S
  have a : AEStronglyMeasurable f (Measure.map R (μ.prod μ)) := by
    rw [m.map_eq]
    exact (cont_int b).aestronglyMeasurable
  have x : (∫ z, f (R z) ∂μ.prod μ) = ∫ z, f z ∂μ := by
    rw [← integral_map m.measurable.aemeasurable a,m.map_eq]
  exact x.symm.trans (integral_prod _ i)

lemma patch_mul (q : Detached S h) (f : Field N → ℂ) (U : Field N) :
    patch S (fun V => f V * h V) U = patch S f U * h U := by
  simp only [patch,q _ _,integral_mul_const]

end YMCS.Marked.Replicas
end
