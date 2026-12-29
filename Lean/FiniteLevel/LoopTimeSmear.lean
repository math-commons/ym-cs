import LoopTimeMeasurable
/-!
# Dominated convergence for physical-time test functions along measurable clocks
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

variable {α : Type} [MeasurableSpace α] {ν : Measure α} {X : α → Tape ℝ} {F : α → ℂ}
  {W : I → α → ℂ} {w₀ : α → ℂ}

structure Smears (f : Filter I) (W : I → α → ℂ) (F : α → ℂ) : Prop where
  measurable : ∀ j, Measurable (W j)
  bounded : ∃ C : ℝ, ∀ᶠ j in f, ∀ x, ‖W j x‖ ≤ C
  pointwise : ∀ x, Tendsto (fun j => W j x) f (𝓝 (F x))

lemma Smears.weighted [f.IsCountablyGenerated] (h : Smears f W F) (k : Integrable w₀ ν) :
    Tendsto (fun j => ∫ x, w₀ x * W j x ∂ν) f (𝓝 (∫ x, w₀ x * F x ∂ν)) := by
  obtain ⟨C,b⟩ := h.bounded
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖w₀ x‖ * C)
    (Eventually.of_forall fun j => k.aestronglyMeasurable.mul
      (h.measurable j).aestronglyMeasurable) ?_ (k.norm.mul_const _)
    (Eventually.of_forall fun x => (h.pointwise x).const_mul _)
  filter_upwards [b] with j a
  exact Eventually.of_forall fun x => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (a x) (norm_nonneg _))

theorem Smears.L1 [f.NeBot] [f.IsCountablyGenerated] (h : Smears f W F) (k : Integrable w₀ ν) :
    Tendsto (fun j => ∫ x, ‖w₀ x‖ * ‖W j x - F x‖ ∂ν) f (𝓝 0) := by
  obtain ⟨C,b⟩ := h.bounded
  have m : Measurable F :=
    measurable_of_tendsto_metrizable' f h.measurable (tendsto_pi_nhds.mpr h.pointwise)
  have d (x : α) : ‖F x‖ ≤ C :=
    le_of_tendsto (h.pointwise x).norm (b.mono fun _ a => a x)
  rw [← integral_zero α ℝ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖w₀ x‖ * (C+C))
    (Eventually.of_forall fun j => k.norm.aestronglyMeasurable.mul
      ((h.measurable j).sub m).norm.aestronglyMeasurable) ?_ (k.norm.mul_const _) ?_
  · filter_upwards [b] with j a
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖w₀ x‖ * ‖W j x - F x‖)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (a x) (d x)))
        (norm_nonneg _)
  exact Eventually.of_forall fun x => by
    simpa using (((h.pointwise x).sub_const (F x)).norm.const_mul ‖w₀ x‖)

theorem HasLimit.sample_smears (a : G.HasLimit f l S) (h : ScheduleMeasurable X)
    (m : ∀ j, Measurable (p j)) (k : ∀ x, G.Tracks f p (X x)) :
    Smears f (fun j x => G.sample l p (X x) j) (fun x => S (X x)) :=
  ⟨fun j => h.readout (m j) (moment (G.beta j) l (G.loops j)),
   ⟨1,a.grows.even.mono fun _ b _ => moment_le _ _ _ b _⟩,
   fun x => a.sample (k x)⟩

lemma HasLimit.thermal_smears (a : G.HasLimit f l S) (h : ScheduleMeasurable X) :
    Smears f (fun j x => G.thermal l (X x) j) (fun x => S (X x)) :=
  a.sample_smears h G.round_measurable (fun _ => a.grows.tracks _)

theorem HasLimit.integrate [f.IsCountablyGenerated] (a : G.HasLimit f l S)
    (h : ScheduleMeasurable X) (k : Integrable w₀ ν) :
    Tendsto (fun j => ∫ x, w₀ x * G.thermal l (X x) j ∂ν) f
      (𝓝 (∫ x, w₀ x * S (X x) ∂ν)) :=
  (a.thermal_smears h).weighted k

end Grid

#print axioms Grid.Smears.weighted
#print axioms Grid.Smears.L1
#print axioms Grid.HasLimit.sample_smears
#print axioms Grid.HasLimit.thermal_smears
#print axioms Grid.HasLimit.integrate

end YMCS.Torus.WilsonLoop.Time
