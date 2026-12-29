import StripCutWordBandEventL2WilsonOptimal
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval
/-! From separating real coordinates to exact optimization over polynomials via Stone–Weierstrass. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
variable [TopologicalSpace X] {σ : Type} {b : σ → C(X,ℝ)}

def Separates (b : σ → C(X,ℝ)) :=
  ∀ x y : X, (∀ i, b i x = b i y) → x = y

def poly (b : σ → C(X,ℝ)) (p : MvPolynomial σ ℝ) : C(X,ℝ) :=
  MvPolynomial.aeval b p

omit [MeasurableSpace X] in
lemma separates_range (s : Separates b) :
    (MvPolynomial.aeval (R:=ℝ) b).range.SeparatesPoints := by
  intro x y e
  have t : ¬ ∀ i, b i x = b i y := fun h => e (s x y h)
  obtain ⟨i,h⟩ := not_forall.mp t
  exact ⟨_,⟨b i,⟨MvPolynomial.X i,MvPolynomial.aeval_X b i⟩,rfl⟩,h⟩

variable [CompactSpace X]

omit [MeasurableSpace X] in
theorem poly_near (s : Separates b) : Near (poly b) := by
  intro f δ h
  obtain ⟨⟨g,⟨p,hp⟩⟩,w⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      _ (separates_range s) f δ h
  refine ⟨p,?_⟩
  change ‖g-f‖ < δ at w
  rw [← hp] at w
  exact w

theorem poly_sup [BorelSpace X] [NormalSpace X] [ρ.WeaklyRegular] (s : Separates b)
    (e : Valid ρ ν) :
    IsLUB (Set.range fun p => gain ρ ν (poly b p)) (value ρ ν) :=
  exact_sup e (poly_near s)

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
