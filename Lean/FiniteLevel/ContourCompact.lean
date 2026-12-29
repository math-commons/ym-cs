import ContourHaar
/-!
# Exact fixed-domain contour deformation in an arbitrary finite-dimensional real fiber
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour.Shift.Density

open MeasureTheory Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {p : Shift E F} (f : p.Density)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


lemma differential {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 2) :
    HasDerivAt (fun r => ∫ w in p.K, f.pull r w ∂μ) 0 s := by
  have hc : IsCompact p.box := isCompact_Icc.prod p.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn f.cv
  have ho := Icc_mem_nhds hs.1 hs.2
  have hi {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 2) : IntegrableOn (f.pull r) p.K μ :=
    (slice (p := p) (g := f.pull) f.cp hr).integrableOn_compact p.compact
  have hd : IntegrableOn (f.velocity s) p.K μ :=
    (slice (p := p) (g := f.velocity) f.cv (Ioo_subset_Icc_self hs)).integrableOn_compact p.compact
  rw [← f.stationary_integral μ (Ioo_subset_Icc_self hs)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f.pull) (F' := f.velocity) (μ := μ.restrict p.K) (bound := fun _ => C) ho
    ?_ (hi (Ioo_subset_Icc_self hs)) hd.aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [ho] with r hr
    exact (hi hr).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem p.compact.measurableSet] with w hw
    exact fun r hr => hC (r,w) ⟨hr,hw⟩
  · exact (continuousOn_const.integrableOn_compact p.compact)
  · filter_upwards [ae_restrict_mem p.compact.measurableSet] with w hw
    exact fun r hr => f.derivative r hr w hw

theorem compact_shift :
    (∫ w in p.K, f.f (p.embed w + p.χ w • p.q) * (1 + p.slope w) ∂μ) =
    ∫ w in p.K, f.f (p.embed w) ∂μ := by
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero
    (f := fun r => ∫ w in p.K, f.pull r w ∂μ)
    (convex_Ioo (-1:ℝ) 2).isPreconnected
    (fun s hs => (f.differential μ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (f.differential μ hs).deriv)
    (show (1:ℝ) ∈ Set.Ioo (-1) 2 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Ioo (-1) 2 by constructor <;> norm_num)
  simpa [pull,motion,J] using eq

#print axioms differential
#print axioms compact_shift

end YMCS.Contour.Shift.Density
