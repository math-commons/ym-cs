import WSignedWindows
import WSignalDirected
/-!
# Each fixed mode has a unique positive bilateral Laplace law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
variable {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) (p : ℕ) (m : Index)
    {t c γ : ℝ}

def transform (R : Responses) (p : ℕ) (m : Index) (s : ℝ) :=
  (curve R p m (1/2+s)).re

include A in
theorem wave_law : ∃! μ : FiniteMeasure ℝ, Laplace μ (transform R p m) := by
  obtain ⟨a,v⟩ := A.restrict (fun _ => p) (fun _ => window m)
  have h := unique_superposition (fun _ : Unit => 0) (fun _ => 1)
    (v.centered a) (v.continuous a)
  have e : spectrum (changeTests R (fun _ => p) (fun _ => window m))
      (fun _ : Unit => 0) (fun _ => 1) = transform R p m := by
    funext s
    simp [spectrum,combo,changeTests,transform,curve]
  rwa [e] at h

include A in
lemma envelope_bound (d : t ∈ Set.Ioo (0:ℝ) 1) :
    (curve R p m t).re ≤ envelope θ t + 3 := by
  obtain ⟨a,v⟩ := A.restrict (fun _ => p) (fun _ => window m)
  have h := v.dominate a 0 0 d
  change ‖R p p (window m) (window m) t‖ ≤ _ at h
  rw [curve,Complex.sub_re,Complex.one_re]
  linarith only [(Complex.re_le_norm _).trans h]

#print axioms transform
#print axioms wave_law
#print axioms envelope_bound
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
