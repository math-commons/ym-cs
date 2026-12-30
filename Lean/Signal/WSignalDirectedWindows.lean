import WSignalDescribe
/-!
# A fixed momentum, a finite energy interval and an explicit early time slope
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

def Directed (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) :=
  ∃ (δ γ r w ε : ℝ) (S : Finset Index), 0 < δ ∧ δ < 1/2 ∧ 0 < γ ∧
    0 < r ∧ r < w ∧ 0 < ε ∧ (∀ m ∈ S, Odd (m 0)) ∧
    ∀ (φ : ℕ → ℕ) (v : ℕ → ℝ) (p : ℕ) (R : Responses),
      StrictMono φ → v p = 10*α →
      TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k
        (probeLengths l h.val v ∘ φ) θ R →
      ∃ m ∈ S, DirectedMode R p m (δ^2) δ γ r w ε

theorem directed_modes (u : Located l k h θ α z) : Directed l k h θ α z := by
  obtain ⟨δ,γ,r,w,ε,S,t,v,e,a,l,c,b,y⟩ := u
  refine ⟨δ,γ,r,w,ε,S,t,v,e,a,l,c,b,?_⟩
  intro φ x p R q d h
  obtain ⟨m,j,g⟩ := y φ x p R q d h
  exact ⟨m,j,describe h p m g a v e c⟩

#print axioms Directed
#print axioms directed_modes

theorem directed_windows :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Windows l k h t θ z ∧ Directed l k h θ α z := by
  obtain ⟨L,v⟩ := energy_window
  refine ⟨L,?_⟩
  intro l o g b k
  obtain ⟨t,p,s,H,y⟩ := v l o g b k
  refine ⟨t,p,s,H,?_⟩
  intro h j θ a c
  filter_upwards [y h j θ a c] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  exact ⟨e.1,e.2.1,directed_modes e.2.2⟩

#print axioms directed_windows
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
