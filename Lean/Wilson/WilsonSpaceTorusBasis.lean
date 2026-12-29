import WilsonSpaceTorusLipschitz
/-!
# One subsequence for a countable dense system of spatial test functions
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


def Aperture (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ) (θ : ℝ) :=
  ∀ p, OpenData N b k (fun i => boxSquare (N i) (L i p)) θ atTop

def expand (L : ℕ → ℕ → ℕ) (i n : ℕ) := L i (Nat.unpair n).1

def catalog (N : ℕ → Shape) (i n : ℕ) := sample (N i) (windows (Nat.unpair n).2)

structure BasisData (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (θ : ℝ) (W : ℕ → ℕ → ℝ → ℂ) : Prop where
  tests : Aperture N b k L θ
  recorded : Records N b k (expand L) (catalog N) W

theorem Aperture.catalog (d : Aperture N b k L θ) :
    Palette N b k (expand L) (catalog N) θ :=
  ⟨fun p => d (Nat.unpair p).1,fun _ => Eventually.of_forall fun _ => sample_mass _ _⟩

theorem Aperture.select (d : Aperture N b k L θ) :
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
      BasisData (N ∘ φ) (b ∘ φ) k (L ∘ φ) θ W := by
  obtain ⟨φ,W,h,r⟩ := d.catalog.records
  exact ⟨φ,W,h,fun p => (d p).pull h.tendsto_atTop,r⟩

def tested (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (f g : Window) (i : ℕ) (t : ℤ) :=
  1 + stencil (sample (N i) f) (sample (N i) g) (plate N b k L p q i t)

theorem BasisData.basic (d : BasisData N b k L θ W) (p q r s : ℕ) :
    MixLimit (span N) (tested N b k L p q (windows r) (windows s)) atTop
      (W (Nat.pair p r) (Nat.pair q s)) := by
  intro t u x near
  refine (d.recorded _ _ _ u _ near).congr ?_
  intro i
  unfold ink tested plate
  simp only [expand,catalog,Nat.unpair_pair]

#print axioms Aperture.catalog
#print axioms Aperture.select
#print axioms BasisData.basic
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
