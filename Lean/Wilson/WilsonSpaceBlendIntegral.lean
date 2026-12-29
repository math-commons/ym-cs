import WilsonSpaceBlendCenter
/-!
# Strong contact convergence for arbitrary spatial mixtures
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}

variable (r : Records N b k L F W)

include h

theorem Palette.dominate (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖mixedStep (span N i) (ink N b k L F p q i) t‖ ≤ envelope θ t + 2 := by
  have z : ∀ᶠ i in atTop, ∀ v w, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖plate N b k L p q i ⌊t * span N i⌋ v w‖ ≤ envelope θ t + 1 := by
    apply all_positions
    intro v w
    filter_upwards [(h.pair p q v w).dominate 0 2] with i j
    exact fun _ u => (norm_sub_le _ _).trans (add_le_add (j _ u) norm_one.le)
  filter_upwards [z,h.prices p,h.prices q] with i c u w
  intro t r
  rw [mixedStep,ink]
  have a := (norm_nonneg _).trans (c 0 0 t r)
  refine (norm_add_le _ _).trans ((add_le_add norm_one.le
    (stencil_unit u w a (fun v z => c v z t r))).trans_eq ?_)
  ring

include r


theorem Records.dominate (p q : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    ‖W p q t‖ ≤ envelope θ t + 2 :=
  le_of_tendsto (r p q t u _ ((h.origin p).prices.samples t)).norm
    ((h.dominate p q).mono (fun _ v => v _ u))

theorem Records.integrable (p q : ℕ) (lt : θ < 1) :
    IntegrableOn (W p q) (Set.Ioo 0 1) := by
  apply (((show Integrable _ clock from integrable_envelope lt).add (integrable_const (2:ℝ)))).mono' ((r.continuous h p q).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
  exact r.dominate h p q u

theorem Records.strong (p q : ℕ) (lt : θ < 1) :
    Tendsto (fun i => ∫ t in Set.Ioo (0:ℝ) 1,
        ‖mixedStep (span N i) (ink N b k L F p q i) t - W p q t‖) atTop (𝓝 0) := by
  have m := (r.continuous h p q).aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have d := (show Integrable _ clock from integrable_envelope lt).add (integrable_const (2:ℝ))
  conv_rhs => rw [← integral_zero (μ:=volume.restrict (Set.Ioo (0:ℝ) 1)) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun i t => ‖mixedStep (span N i) (ink N b k L F p q i) t - W p q t‖)
    (f:=fun _ => (0:ℝ)) (fun t => (envelope θ t + 2) + (envelope θ t + 2))
    (Eventually.of_forall (fun i => ?_)) ?_ (d.add d) ?_
  · exact ((measurable_mixedStep _ _).aestronglyMeasurable.sub m).norm
  · filter_upwards [h.dominate p q] with i c
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (c t u) (r.dominate h p q u))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
  have z := ((r p q _ u _ ((h.origin p).prices.samples t)).sub_const (W p q t)).norm
  rw [sub_self,norm_zero] at z
  exact z


#print axioms Palette.dominate
#print axioms Records.dominate
#print axioms Records.integrable
#print axioms Records.strong
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
