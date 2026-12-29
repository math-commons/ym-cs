import LoopStepFrequencyOpen
/-!
# From a weak limit at each momentum to a rank bound in every positive frequency band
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

namespace Step
open Reference Vacuum.Forest

namespace Frequency
open scoped ComplexInnerProductSpace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A spectral realization on a Hilbert space, stripped to the data needed
for counting. The measures μ n already include a positive normalization
and the change of energy units E ↦ E/(2πn). At n=0 no support is required.
The implication support is just vanishing of the spectral measure on a
window with zero subspace, expressed by contraposition. -/
structure Law where
  mode : ℕ → Submodule ℂ H
  window : ℝ → ℝ → Submodule ℂ H
  mono : ∀ {a b c d}, a ≤ c → d ≤ b → window c d ≤ window a b
  separate : ∀ {a b c d}, b < c → ∀ {x}, x ∈ window a b →
    ∀ {y}, y ∈ window c d → ⟪x,y⟫ = 0
  orthogonal : ∀ {i j}, i ≠ j → ∀ {x}, x ∈ mode i → ∀ {y}, y ∈ mode j → ⟪x,y⟫ = 0
  μ : ℕ → FiniteMeasure ℝ
  ν : FiniteMeasure ℝ
  limit : Tendsto μ atTop (𝓝 ν)
  positive : ∀ {u v : ℝ}, 1 < u → u < v → 0 < (ν : Measure ℝ) (Set.Ioo u v)
  support : ∀ {n : ℕ}, 0 < n → ∀ {u v : ℝ}, 0 < (μ n : Measure ℝ) (Set.Ioo u v) →
    ∃ x ∈ mode n, x ∈ window (u*(2*Real.pi*n)) (v*(2*Real.pi*n)) ∧ x ≠ 0

namespace Law
variable {H} (L : Law H)

theorem active {u v : ℝ} (hu : 2 * Real.pi < u) (hv : u < v) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ L.mode n, x ∈ L.window (u*n) (v*n) ∧ x ≠ 0 := by
  have pi : 0 < 2 * Real.pi := by positivity
  have p := L.positive ((one_lt_div pi).mpr hu) (div_lt_div_of_pos_right hv pi)
  filter_upwards [persistence L.limit isOpen_Ioo p, eventually_gt_atTop (0:ℕ)] with n q np
  have replace (t : ℝ) : t / (2 * Real.pi) * (2 * Real.pi * n) = t * n := by
    rw [← mul_assoc,div_mul_cancel₀ _ pi.ne']
  simpa only [replace] using L.support np q

/-- Rank implication including the passage through the limit. This does
not assume finite-dimensional energy windows or a uniform rate for the
weak convergence. -/
theorem superlinear {a b : ℝ} (ha : 0 < a) (hb : a < b) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ (q m : ℕ) (f : Fin q × Fin m → H),
      C * R ≤ (Fintype.card (Fin q × Fin m) : ℝ) ∧
        (∀ i, f i ∈ L.window (a*R) (b*R)) ∧ LinearIndependent ℂ f :=
  Bands.superlinear ⟨L.mode,L.window,L.mono,L.separate,L.orthogonal,L.active⟩ ha hb C

end Law
end Frequency

end Step

#print axioms Step.Frequency.Law.active
#print axioms Step.Frequency.Law.superlinear

end YMCS.Torus.WilsonLoop.Time
