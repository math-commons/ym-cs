import TrackMean
import WatchTrace
/-!
# Keep the explicit tensor structure in the gauge-projected Gram factor
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}
variable (q : Rotation G J ρ) (c : Continuous act.uncurry) (u : ∀ i, Continuous (φ i))

def image (act : G → X → X) (φ : I → X → ℂ) (ρ : G → Mat J) (x : X) :
    Matrix (I × J) J ℂ :=
  Matrix.of fun i j => ∫ g, φ i.1 (act g x) * ρ g i.2 j ∂ν

include q c u

omit [IsTopologicalGroup G] [Fintype I] in
lemma image_cont [FirstCountableTopology X] [LocallyCompactSpace X] :
    Continuous (image ν act φ ρ) := by
  apply continuous_matrix
  intro i j
  exact Bridge.cont ν (F:=fun x g => φ i.1 (act g x) * ρ g i.2 j)
    (((u _).comp (c.comp continuous_swap)).mul ((q.smooth _ _).comp continuous_snd))

variable [ν.IsHaarMeasure]

lemma gram_entry (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ y x, K y x = ∑ i, conj (φ i y) * φ i x) (y x : X) (i j : J) :
    ((image ν act φ ρ y)ᴴ * image ν act φ ρ x) i j =
      ∫ g, (K y (act g x) • ρ g) i j ∂ν := by
  let w (l : I × J) (j : J) (x : X) (g : G) := φ l.1 (act g x) * ρ g l.2 j
  have a (l : I × J) (j : J) (x : X) : Continuous (w l j x) :=
    ((u _).comp (c.comp (continuous_id.prodMk continuous_const))).mul (q.smooth _ _)
  simp only [image,mul_apply,conjTranspose_apply,of_apply,Complex.star_def]
  rw [gram_integral ν (fun l => a l i y) (fun l => a l j x)]
  apply Bridge.orbit ν
  intro g h
  change ∑ l, conj (w l i y g) * w l j x (g*h) = _
  change ((slice (fun k => φ k (act g y)) (ρ g))ᴴ *
    slice (fun k => φ k (act (g*h) x)) (ρ (g*h))) i j = _
  rw [adj_slice,← d,m,s,q.cancel]

#print axioms image_cont
#print axioms gram_entry

end Track
end YMCS.Torus.WilsonLoop.Time
