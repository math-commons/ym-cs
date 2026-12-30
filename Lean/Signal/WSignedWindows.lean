import WSignedWitness
/-! Simultaneous sharp-window limits and dynamical Fourier detection on one physical cube. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

open scoped InnerProductSpace

def Windows (l : ℕ+) (k : ℕ) (h : ℕ+) (t θ z : ℝ) :=
  ∀ w : ℕ → ℝ, (∀ p, w p ∈ Set.Ioc (0:ℝ) t) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Time.Separation.Family (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k
        (probeLengths l h.val w ∘ φ) θ w

theorem Regime.windows (r : Regime l k h t θ α z) (s : t ≤ 1) :
    Windows l k h t θ z := by
  intro w v
  have aperture : Aperture (Mesh l h) (ScaleAt l h z) k
      (probeLengths l h.val w) θ := fun i => r.1.fixed (v i)
  obtain ⟨φ,R,W,g,a,b⟩ := joint_choice aperture
  have m := space_mesh (h:=h) r.1.scale g
  obtain ⟨E,i,j,c,y,B⟩ := a.space
  obtain ⟨D,i',j',c',g',Z,_⟩ := a.tests.with_point.reconstruct r.1.small b
  exact ⟨φ,g,R,W,fun p q x => smoothPart a B m b Z p q x.1 x.1 x.2,m,a,b,
    fun i j => response_kernel a B m b Z (cube_setting r.1.scale g s v a r.1.small i j)⟩

theorem visible_windows :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Windows l k h t θ z ∧ Detected l k h θ α z := by
  obtain ⟨L,v⟩ := regimes
  refine ⟨L,?_⟩
  intro l o g b k
  obtain ⟨t,p,s,H,y⟩ := v l o g b k
  refine ⟨t,p,s,H,?_⟩
  intro h j θ a c
  filter_upwards [y h j θ a c] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  exact ⟨e.1,e.2.windows s,e.2.detected⟩

#print axioms Regime.windows
#print axioms visible_windows

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
