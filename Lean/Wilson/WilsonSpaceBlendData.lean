import WilsonSpaceBlendPositive
/-!
# Countable families of lattice probes with uniformly bounded spatial mass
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


def plate (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q i : ℕ) (t : ℤ) (v w : Plane.Base (N i)) : ℂ :=
  across (b i) k (atPlace v (L i p)) (atPlace w (L i q)) t - 1

def ink (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (p q i : ℕ) (t : ℤ) :=
  1 + stencil (F i p) (F i q) (plate N b k L p q i t)

structure Palette (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (L : ℕ → ℕ → ℕ) (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (θ : ℝ) : Prop where
  origin : ∀ p, OpenData N b k (fun i => boxSquare (N i) (L i p)) θ atTop
  prices : ∀ p, ∀ᶠ i in atTop, ∑ x, ‖F i p x‖ ≤ 1

theorem Palette.pull (h : Palette N b k L F θ) {f : ℕ → ℕ} (g : Tendsto f atTop atTop) :
    Palette (N ∘ f) (b ∘ f) k (L ∘ f) (fun i => F (f i)) θ :=
  ⟨fun p => (h.origin p).pull g,fun p => g.eventually (h.prices p)⟩

theorem Palette.pair (h : Palette N b k L F θ) (p q : ℕ)
    (v w : ∀ i, Plane.Base (N i)) : MixedData N b k
      (fun i => triple (L i p) (v i) (v i) (atPlace (w i) (L i q))) θ atTop :=
  triple_data (h.origin p) ((h.origin q).placed w) _ _

#print axioms plate
#print axioms ink
#print axioms Palette
#print axioms Palette.pull
#print axioms Palette.pair
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
