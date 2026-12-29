import WilsonSpaceTorusCauchy
/-!
# A single subsequence for every continuous spatial test pair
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


variable {W : ℕ → ℕ → ℝ → ℂ}

variable (d : BasisData N b k L θ W)
    {f g : Window}


abbrev Responses := ℕ → ℕ → Window → Window → ℝ → ℂ

structure TorusLimit (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (L : ℕ → ℕ → ℕ) (θ : ℝ) (R : Responses) : Prop where
  tests : Aperture N b k L θ
  limit : ∀ p q f g, MixLimit (span N) (tested N b k L p q f g) atTop (R p q f g)

theorem BasisData.extend (d : BasisData N b k L θ W) :
    ∃ R, TorusLimit N b k L θ R := by
  have l (p q : ℕ) (f g : Window) (t : ℝ) : ∃ z : ℂ, t ∈ Set.Ioo (0:ℝ) 1 →
      Tendsto (fun i => tested N b k L p q f g i (slotAt (span N) t i)) atTop (𝓝 z) := by
    by_cases h₀ : t ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨z,w⟩ := d.fine p q f g h₀ ((d.tests p).prices.samples t)
      exact ⟨z,fun _ => w⟩
    exact ⟨0,fun e => (h₀ e).elim⟩
  choose R u using l
  refine ⟨R,d.tests,?_⟩
  intro p q f g t h x a
  obtain ⟨z,w⟩ := d.fine p q f g h a
  rw [d.same p q f g h a ((d.tests p).prices.samples t) w (u p q f g t h)] at w
  exact w

theorem Aperture.continuum (u : Aperture N b k L θ) :
    ∃ (φ : ℕ → ℕ) (R : Responses), StrictMono φ ∧
      TorusLimit (N ∘ φ) (b ∘ φ) k (L ∘ φ) θ R := by
  obtain ⟨φ,W,h,d⟩ := u.select
  obtain ⟨R,z⟩ := d.extend
  exact ⟨φ,R,h,z⟩

#print axioms TorusLimit
#print axioms BasisData.extend
#print axioms Aperture.continuum
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
