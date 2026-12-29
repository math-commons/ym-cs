import LoopTimeUnitCells
/-!
# Discrete one-link energy and norm converge to the exact physical quantities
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

open scoped NNReal InnerProductSpace
open UnitTime

variable {D : RowsAt I}

def sizeAt (G : Grid I) (D : RowsAt I) (a : TestWord) (j : I) : ℝ :=
  (gram (G.unitTicks j) (D j a) 0).re

def energyAt (G : Grid I) (D : RowsAt I) (a : TestWord) (j : I) : ℝ :=
  (UnitTime.energy (G.unitTicks j) (D j a)).re

def excess (G : Grid I) (D : RowsAt I) (μ : ℝ) (a : TestWord) (j : I) : ℝ :=
  μ * G.sizeAt D a j - G.energyAt D a j

lemma converge_bounded [f.IsCountablyGenerated] {α : Type} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {F : I → α → ℂ} {K : α → ℂ}
    (m : ∀ j, Measurable (F j)) {C : ℝ} (p : ∀ᶠ j in f, ∀ x, ‖F j x‖ ≤ C)
    (w : ∀ᵐ x ∂ν, Tendsto (fun j => F j x) f (𝓝 (K x))) :
    Tendsto (fun j => ∫ x, F j x ∂ν) f (𝓝 (∫ x, K x ∂ν)) ∧
      ∀ᶠ j in f, Integrable (F j) ν :=
  ⟨tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun j => (m j).aestronglyMeasurable)
      (p.mono fun _ h => Eventually.of_forall h) (integrable_const C) w,
    p.mono fun j h => (integrable_const C).mono' (m j).aestronglyMeasurable
      (Eventually.of_forall h)⟩

variable [f.IsCountablyGenerated] (h : G.RowLimit f S D) (a : TestWord)
include h

lemma RowLimit.energy : Tendsto (G.energyAt D a) f (𝓝 (trialEnergy S a 0)) := by
  let F := fun j : I => jump (G.unitTicks j) (bend (G.unitTicks j) (D j a))
  let X := fun j t => F j (UnitTime.cell (G.unitTicks j) t)
  have m (j) : Measurable (X j) := (measurable_of_countable (F j)).comp (cell_measurable (G.unitTicks j))
  obtain ⟨C,e⟩ := h.bounded
  have b : ∀ᶠ j in f, ∀ t, ‖X j t‖ ≤ 2*(4*C) :=
    e.mono fun j p _ => jump_bound _ _ (bend_bound _ _ (p a)) _
  have w := (converge_bounded slit m b (on_slit.mono fun _ u => h.integral_one a u)).1
  have d := Complex.continuous_re.continuousAt.tendsto.comp w
  simp only [trialEnergy,Nat.cast_zero,zero_add]
  refine d.congr' ?_
  filter_upwards [h.grows.unit_pos] with j p
  exact congrArg Complex.re ((quadrature p (F j)).trans (energy_average _ _).symm)

lemma RowLimit.size : Tendsto (G.sizeAt D a) f (𝓝 (trialSize S a 0)) := by
  let F := fun j : I => bend (G.unitTicks j) (D j a)
  let X := fun j (z : ℝ × ℝ) => F j
    (UnitTime.cell (G.unitTicks j) z.1 + UnitTime.cell (G.unitTicks j) z.2)
  have m (j) : Measurable (X j) :=
    (measurable_of_countable _).comp (((cell_measurable _).comp measurable_fst).add
      ((cell_measurable _).comp measurable_snd))
  obtain ⟨C,e⟩ := h.bounded
  have b : ∀ᶠ j in f, ∀ t, ‖X j t‖ ≤ 4*C := e.mono fun _ p _ => bend_bound _ _ (p a) _
  have t : ∀ᵐ z : ℝ × ℝ ∂slit.prod slit, Tendsto (fun j => X j z) f
      (𝓝 (scanBend S a (z.1.toNNReal + z.2.toNNReal))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae on_slit,
      Measure.quasiMeasurePreserving_snd.ae on_slit] with _ p q
    exact h.integral_two a p q
  obtain ⟨w,i⟩ := converge_bounded (slit.prod slit) m b t
  have d := Complex.continuous_re.continuousAt.tendsto.comp w
  simp only [trialSize,Nat.cast_zero,zero_add]
  refine d.congr' ?_
  filter_upwards [h.grows.unit_pos,i] with j p q
  exact congrArg Complex.re ((quadrature_two p (F j) q).trans (gram_zero _ _).symm)

theorem RowLimit.excess (μ : ℝ) : Tendsto (G.excess D μ a) f (𝓝 (deficit μ S a)) :=
  ((h.size a).const_mul μ).sub (h.energy a)

end Grid

#print axioms Grid.converge_bounded
#print axioms Grid.RowLimit.energy
#print axioms Grid.RowLimit.size
#print axioms Grid.RowLimit.excess

end YMCS.Torus.WilsonLoop.Time
