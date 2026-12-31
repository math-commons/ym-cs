import ParityWilsonComparison
import ParityMatchBand
/-!
# The actual Wilson comparison and the centered symbol on the same mesh

Both terms use the torus count 8mn. The diagonal and shear sites
are the original sites across the seam. The interacting remainder
retains the partition ratio and the factor n⁵, with n = d/a.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Curvature.Block.Clover
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {g L : ℝ} (m : ℕ+) (j : ℕ)

def sideIndex : ℕ+ := ⟨count m j, by have := large m j; omega⟩

def testPoints (r : Fin 2) : Point (sideIndex m j) :=
  fun i => if i = 2 then ↑(index m j r) else 0

def wilson (g : ℝ) := YMCS.Curvature.Block.Clover.comparison g (gap j) (testPoints m j 0) (testPoints m j 1)

def regulatorError (g : ℝ) := wilson m j g - model m g j

def interactingError (g : ℝ) (hL : 0 < L) := scaled m j g hL - wilson m j g

theorem mesh_distance (hL : 0 < L) :
    distance L (fraction m) / (grid m j hL).a = gap j := by
  change 2 * (1 / (16 * (m.val:ℝ))) * L / (L / count m j) = _
  unfold count
  push_cast
  have hp : (0:ℝ) < m.val := by positivity
  field_simp
  ring

theorem interacting_formula (hg : 0 < g) (hL : 0 < L) :
    let x := testPoints m j 0
    let y := testPoints m j 1
    interactingError m j g hL = g * (gap j:ℝ)^5 / 4 *
      (scaledAverage (beta g (grid m j hL).a) x y - gaussianTerm x y) := by
  have a := exact_difference (sideIndex m j) (testPoints m j) (grid m j hL).pos hg
    (distance L (fraction m))
  have b : 0 ≤ beta g (grid m j hL).a := (beta_pos hg (obs m j hL)).le
  rw [mesh_distance,level_one_integral _ b] at a
  exact a

theorem split_comparison (g : ℝ) (hL : 0 < L) :
    scaled m j g hL - model m g j =
      interactingError m j g hL + regulatorError m j g := by
  unfold interactingError regulatorError
  ring

theorem two_errors (hg : 0 < g) (hL : 0 < L) {r s : ℝ}
    (h : ∃ᶠ j in atTop, interactingError m j g hL ≤ r ∧ regulatorError m j g ≤ s)
    (b : r+s ≤ reserve g) :
    continuumOdd hL m hg ≤ -reserve g := by
  apply le_of_tendsto_of_frequently (scaled_limit m hg hL)
  apply h.mono
  rintro i ⟨u,v⟩
  linarith only [split_comparison m i g hL,model_bound m hg i,b,u,v]

#print axioms mesh_distance
#print axioms interacting_formula
#print axioms split_comparison
#print axioms two_errors
end YMCS.Torus.ParityClover.Grid
end
