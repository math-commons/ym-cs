import WilsonSpacePacketGrid
/-!
# A product bound at all four corners gives square-integrable kernels
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)


def both := clock.prod clock

lemma both_ae : ∀ᵐ x ∂both, x.1 ∈ Set.Ioo (0:ℝ) 1 ∧ x.2 ∈ Set.Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae clock_ae).and
    (Measure.quasiMeasurePreserving_snd.ae clock_ae)

include r

theorem square_slots (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂both,
      ‖slots N b k C p q i x‖ ^ 2 ≤ budget θ x.1 * budget θ x.2 := by
  filter_upwards [slots_budget r p q] with i h
  filter_upwards [both_ae] with x hx
  rcases x with ⟨s,t⟩
  have a := h s hx.1 t hx.2
  have z := h t hx.2 s hx.1
  rw [show slots N b k C p q i (t,s) = slots N b k C p q i (s,t) by
    simp only [slots,gap,add_comm]] at z
  rw [sq]
  exact mul_le_mul a z (norm_nonneg _) ((norm_nonneg _).trans a)

theorem tends_slots_ae (p q : ℕ) :
    ∀ᵐ x ∂both, Tendsto (fun i => slots N b k C p q i x) atTop (𝓝 (block W p q x)) :=
  both_ae.mono (fun _ h => tends_slots r p q h.1 h.2)

theorem block_measurable (p q : ℕ) : AEStronglyMeasurable (block W p q) both :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun i =>
    (slots_measurable N b k C p q i).aestronglyMeasurable) (tends_slots_ae r p q)

theorem square_block (p q : ℕ) :
    ∀ᵐ x ∂both, ‖block W p q x‖ ^ 2 ≤ budget θ x.1 * budget θ x.2 := by
  filter_upwards [both_ae,tends_slots_ae r p q] with x h hx
  have a : ‖block W p q x‖ ≤ budget θ x.1 :=
    le_of_tendsto hx.norm ((slots_budget r p q).mono fun _ l => l _ h.1 _ h.2)
  have z : ‖block W p q x‖ ≤ budget θ x.2 := by
    simpa only [block,add_comm] using le_of_tendsto (tends_slots r p q h.2 h.1).norm
      ((slots_budget r p q).mono fun _ l => l _ h.2 _ h.1)
  rw [sq]
  exact mul_le_mul a z (norm_nonneg _) ((norm_nonneg _).trans a)

#print axioms both_ae
#print axioms square_slots
#print axioms tends_slots_ae
#print axioms block_measurable
#print axioms square_block
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
