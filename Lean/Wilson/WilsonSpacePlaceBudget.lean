import WilsonSpacePlaceBlock
/-!
# The exact uncut spatial spectra have bounded total mass at every interior lag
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


def planeKernel (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (a : ℕ → ℕ) (x : ℕ → ℤ) (i : ℕ) (v : Plane.Base (N i)) :=
  spatial (b i) k (a i) (x i) v

theorem plane_bounded (u : OpenData N b k (fun i => boxSquare (N i) (a i)) θ atTop)
    (h : t ∈ Set.Ioo (0:ℝ) 1) (y : Near (span N) atTop x t) :
    BoundedPower (planeKernel N b k a x) := by
  obtain ⟨d,l,r⟩ := padding h
  refine ⟨?_,modulus θ (pad t),modulus_pos d,?_⟩
  · filter_upwards [u.legal,u.prices.allowed y h] with i z w
    exact square_positive z.1 z.2.1 z.2.2 w.1.le w.2
  filter_upwards [u.legal,u.prices.cool,
    y.band (δ:=pad t) (by linarith) (by linarith)] with i z j g
  rw [planeKernel,spatial_origin z.1 z.2.1]
  exact (sub_le_self _ zero_le_one).trans (j.bounded d g)

def middle (N : ℕ → Shape) := slotAt (span N) (1/2)

def antipodal (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (a : ℕ → ℕ) :=
  planeKernel N b k a (middle N)

theorem antipodal_bounded (u : OpenData N b k (fun i => boxSquare (N i) (a i)) θ atTop) :
    BoundedPower (antipodal N b k a) :=
  plane_bounded u (t:=1/2) (by norm_num) (u.prices.samples _)

#print axioms plane_bounded
#print axioms antipodal_bounded
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
