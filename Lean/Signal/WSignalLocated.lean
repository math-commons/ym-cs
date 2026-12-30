import WSignalObserved
/-!
# One compact interval and a uniform mass floor before continuum extraction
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
variable {l : ℕ+} {h : ℕ+} {α z : ℝ}

def Located (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) :=
  ∃ (δ γ r w ε : ℝ) (S : Finset Index), 0 < δ ∧ δ < 1/2 ∧ 0 < γ ∧
    0 < r ∧ r < w ∧ 0 < ε ∧ (∀ m ∈ S, Odd (m 0)) ∧
    ∀ (φ : ℕ → ℕ) (v : ℕ → ℝ) (p : ℕ) (R : Responses),
      StrictMono φ → v p = 10*α →
      TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k
        (probeLengths l h.val v ∘ φ) θ R →
      ∃ m ∈ S, Observed R p m (δ^2) δ γ r w ε

theorem locate (u : Detected l k h θ α z) : Located l k h θ α z := by
  obtain ⟨δ,γ,S,a,b,e,o,y⟩ := u
  let B := ceiling θ (δ^2)
  have g : 0 < B := ceiling_pos
  refine ⟨δ,γ,bottom γ B,top (δ^2) γ B,minimum (δ^2) γ B,S,a,b,e,
    bottom_pos e g,top_gt (sq_pos_of_pos a),minimum_pos e,o,?_⟩
  intro φ v p R q d h
  obtain ⟨m,j,t⟩ := y φ v p R q d h
  exact ⟨m,j,observed h p m (sq_pos_of_pos a) b.le e t⟩

#print axioms Located
#print axioms locate
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
