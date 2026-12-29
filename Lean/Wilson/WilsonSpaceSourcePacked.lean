import WilsonSpaceCommuteStone
/-!
# Recording one sharp spatial probe alongside all the smooth test windows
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

variable {R : Responses} (u : TorusLimit N b k L θ R)


def pointWeight (N : Shape) (x : Plane.Base N) : ℂ := if x = 0 then 1 else 0

def sidesWithPoint (L : ℕ → ℕ → ℕ) (i n : ℕ) :=
  if n%2 = 0 then L i (n/2) else expand L i (n/2)

def weightsWithPoint (N : ℕ → Shape) (i n : ℕ) :=
  if n%2 = 0 then pointWeight (N i) else catalog N i (n/2)

lemma point_norm (N : Shape) : ∑ x, ‖pointWeight N x‖ = 1 := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [pointWeight]
  intro x _ h
  simp [pointWeight,h]

lemma sides_point (L : ℕ → ℕ → ℕ) (i p : ℕ) :
    sidesWithPoint L i (2*p) = L i p := by simp [sidesWithPoint]

lemma sides_smooth (L : ℕ → ℕ → ℕ) (i p : ℕ) :
    sidesWithPoint L i (2*p+1) = expand L i p := by
  rw [sidesWithPoint,if_neg (by omega),show (2*p+1)/2=p by omega]

lemma weights_point (N : ℕ → Shape) (i p : ℕ) :
    weightsWithPoint N i (2*p) = pointWeight (N i) := by simp [weightsWithPoint]

lemma weights_smooth (N : ℕ → Shape) (i p : ℕ) :
    weightsWithPoint N i (2*p+1) = catalog N i p := by
  rw [weightsWithPoint,if_neg (by omega),show (2*p+1)/2=p by omega]

theorem Aperture.with_point (h : Aperture N b k L θ) :
    Palette N b k (sidesWithPoint L) (weightsWithPoint N) θ := by
  constructor
  · intro p
    by_cases d : p%2 = 0
    · simp only [sidesWithPoint,d,if_pos]
      exact h _
    simp only [sidesWithPoint,if_neg d,expand]
    exact h _
  intro p
  refine Eventually.of_forall (fun i => ?_)
  rw [weightsWithPoint]
  split
  · exact (point_norm _).le
  exact sample_mass _ _

#print axioms point_norm
#print axioms Aperture.with_point
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
