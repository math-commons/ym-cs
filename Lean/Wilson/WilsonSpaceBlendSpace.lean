import WilsonSpaceBlendPair
/-!
# The full Wilson packet representation also applies to spatial mixtures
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

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}

variable (r : Records N b k L F W)
variable {i : ℕ} {s₀ : ℝ}


theorem Palette.reconstruct (lt : θ < 1) (h : Palette N b k L F θ)
    (r : Records N b k L F W) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E),
      CompleteSpace E ∧ ∃ φ : Point → E,
        Represents W (r.centered h) (r.continuous h) φ ∧
        ∀ p q : ℕ, ∀ f j : Lp ℂ 2 clock,
          reading (block W p q) f j = ⟪smear φ q f,smear φ p j⟫_ℂ := by
  obtain ⟨E,i,j,m,φ,u⟩ := hilbert (r.centered h) (r.continuous h)
  refine ⟨E,i,j,m,φ,u,?_⟩
  intro p q f v
  exact u.identify (fun p q => r.integrable h p q lt) p q (Lp.memLp f) (Lp.memLp v)
    (r.approx h p q lt).mem

def Packet (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (θ : ℝ) :=
  ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
    Palette (N ∘ φ) (b ∘ φ) k (L ∘ φ) (fun j => F (φ j)) θ ∧
    Records (N ∘ φ) (b ∘ φ) k (L ∘ φ) (fun j => F (φ j)) W ∧ θ < 1

theorem Palette.packet (h : Palette N b k L F θ) (lt : θ < 1) : Packet N b k L F θ := by
  obtain ⟨φ,W,m,r⟩ := h.records
  exact ⟨φ,W,m,h.pull m.tendsto_atTop,r,lt⟩

#print axioms Palette.reconstruct
#print axioms Palette.packet
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
