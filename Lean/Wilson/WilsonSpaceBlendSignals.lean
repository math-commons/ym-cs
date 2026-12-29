import WilsonSpaceBlendOrthogonal
/-!
# The lattice response separates into independent spatial momentum blocks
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
variable {χ : ∀ i, ℕ → AddChar (Plane.Base (N i)) ℂ}


def waveWeights (χ : ∀ i, ℕ → AddChar (Plane.Base (N i)) ℂ)
    (i p : ℕ) := frequency (χ i p)

theorem weighted_plate (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (χ : ∀ i, ℕ → AddChar (Plane.Base (N i)) ℂ) (p q i : ℕ) (t : ℤ) :
    ink N b k L (waveWeights (N:=N) χ) p q i t - 1 =
      if χ i p = χ i q then
        coefficient (fun v => plate N b k L p q i t v 0) (χ i p)
      else 0 := by
  rw [ink,add_sub_cancel_left,← mode_conservation]
  unfold modePair
  congr 1
  funext x y
  simp only [plate,displacement,sub_zero]

theorem mode_limit
    (h : Palette N b k L (waveWeights (N:=N) χ) θ)
    (r : Records N b k L (waveWeights (N:=N) χ) W)
    (m : ∀ᶠ i in atTop, χ i p ≠ χ i q) (v : t ∈ Set.Ioo (0:ℝ) 1) :
    W p q t - 1 = 0 := by
  have w := (r p q t v _ ((h.origin p).prices.samples t)).sub_const (1:ℂ)
  refine tendsto_nhds_unique w (tendsto_const_nhds.congr' ?_)
  filter_upwards [m] with i e
  rw [weighted_plate,if_neg e]

theorem mode_power (p i : ℕ) (t : ℤ) :
    (ink N b k L (waveWeights (N:=N) χ) p p i t - 1).re =
      power (spatial (b i) k (L i p) t) (χ i p) := by
  rw [weighted_plate,if_pos rfl]
  simp only [plate,place_origin,power]
  rfl

#print axioms weighted_plate
#print axioms mode_limit
#print axioms mode_power
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
