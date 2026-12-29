import CellLimits
import StripBoxBound
set_option autoImplicit false
open MeasureTheory Filter Finset Matrix Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest.Coupling
open Comparison
noncomputable section
variable {M N D H : Shape} {B : ℝ} {k : ℤ} {m n : ℕ}

open YMCS.StripPrice.Cut
variable {a : ℕ} {x : Site N} {y : Site D} {f : Test N} {g : Test D}

/-- Just the three partition functions and two unnormalized
integrals. The matrix dimensions may vary with the polynomial. -/
def Matrices (B : ℝ) (k : ℤ) (a : ℕ) (H : Shape) (f : Test N) (g : Test D) :=
  ∀ᶠ j : ℕ in atTop, Realization a
    (partition B k j H) (partition B k j D) (partition B k j N)
    (raw B k j f) (raw B k j g)

lemma Matrices.spread (p : 0 ≤ B) (h : Matrices B k a H f g) :
    Spread (Laws.start H B k).zP (Laws.start D B k).zP
      (f.doubled (Laws.start N B k) / (Laws.start N B k).zP)
      (g.doubled (Laws.start D B k) / (Laws.start D B k).zP) := by
  have l (M : Shape) := (Laws.actual_positive M B k).2.ne'
  have u := ((raw_limit p k f).div (partition_limit p k N) (l N)).pow 8
  have v := (((((partition_limit p k H).log (l H)).const_mul 2).sub
    ((partition_limit p k D).log (l D))).const_mul 11).rexp
  refine le_of_tendsto_of_tendsto u
    (v.mul ((raw_limit p k g).div (partition_limit p k D) (l D))) ?_
  filter_upwards [h] with j d
  exact (YMCS.StripPrice.Cut.realize (raw_nonneg p _ _ _) (raw_nonneg p _ _ _) d).bound

/-- A common scale of approximation is unnecessary across different
tests, boxes or flavors. Only the five entries of each comparison
must use one and the same plaquette weight. -/
def FiniteWilson (k : ℤ) (B : ℝ) (a : ℕ) :=
  ∀ (N D H : Shape), Tall (2*a) N → Full a D → Half a H →
  ∀ {x : Site N} {y : Site D} {m : ℕ} {f : Test N} {g : Test D},
    2*(m+2) ≤ a → Twin x y m f g → Matrices B k a H f g

end
end YMCS.Torus.Vacuum.Forest.Coupling
