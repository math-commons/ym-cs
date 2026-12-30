import WSignalPropagate
/-!
# The exact finite signed criterion yields a character on one whole interval of dates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Time.Separation
variable {N : Shape} {k a : ℕ} {β θ γ c δ : ℝ} {u : ℤ}
  (p : Priced N β k a θ)
variable {A B : ℝ} {f : Bump} {S : Finset Index}

include p in
lemma grid_test (d : 0 < δ) (l : δ < 1/2) (y : 0 ≤ B) (s : 128*B < A) (g : 0 < f.mass)
    (v : Detector (localTest f) θ (δ^2) (A^2*f.mass^2/8) S γ)
    (h : 1 ≤ δ^2*(N 2).val) (r : f.mass/2 < f.total N)
    (w : ∃ Q, Trial N β k a f δ A B Q) :
    ∃ m ∈ S, early N β k a (δ^2) γ m := by
  obtain ⟨Q,b⟩ := w
  obtain ⟨u,j,z⟩ := b.witness p.box d h y s ((half_pos g).trans r)
  have v₀ : A^2*f.mass^2/8 ≤ jump N β k a u (localTest f) := by
    have t : (f.mass/2)^2 ≤ (f.total N)^2 := by gcongr
    linarith only [z,mul_le_mul_of_nonneg_left t (sq_nonneg A)]
  obtain ⟨m,x,e⟩ := v.2.2 p ⟨j.1,j.2.trans (by nlinarith)⟩ v₀
  exact ⟨m,x,propagate p v.1 l j m e⟩

#print axioms grid_test
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
