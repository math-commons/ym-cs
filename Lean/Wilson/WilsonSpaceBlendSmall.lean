import WilsonSpaceBlendSpace
/-!
# One fixed-period schedule for arbitrary complex spatial test sequences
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


variable {l : ℕ+} {M : Shape} {β : ℝ} {h : ℕ}


def probeLengths (l : ℕ+) (h : ℕ) (w : ℕ → ℝ) (i p : ℕ) := side l h (w p) i

def SmoothPackets (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (t θ : ℝ) :=
  ∀ w : ℕ → ℝ, (∀ p, w p ∈ Set.Ioc 0 t) →
    ∀ F : ∀ i, ℕ → Plane.Base (lattice l M i) → ℂ,
      (∀ p, ∀ᶠ i in atTop, ∑ x, ‖F i p x‖ ≤ 1) →
      Packet (lattice l M) (levelβ l β) k (probeLengths l h w) F θ

theorem packets (a : Setup l M h β k t θ) : SmoothPackets l M h β k t θ := by
  intro w c F d
  refine Palette.packet ?_ a.small
  exact ⟨fun p => a.fixed (c p),d⟩

theorem weighted_squares (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → SmoothPackets l (cube h) h.val (10*h.val/z) k t θ := by
  obtain ⟨l,o,e,t,b,c,p⟩ := fixed_level k
  refine ⟨l,o,e,t,b,c,?_⟩
  intro θ v y
  obtain ⟨h,r,w,d⟩ := p θ v y
  exact ⟨h,r,w,fun z j a => packets (d z j a)⟩

#print axioms probeLengths
#print axioms packets
#print axioms weighted_squares
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
