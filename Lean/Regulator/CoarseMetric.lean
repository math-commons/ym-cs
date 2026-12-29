import SameBackground

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

namespace Coarse
def project (l : ℕ+) {M : Shape} (x : Point (fine l M) 1) := projectPoint l x

theorem estimate (x y : Point (fine l M) 1) :
    dist (project l x) (project l y) ≤ 1/l.val * dist x y + 6 := by
  let f := resize (Ward.Path.ratio l) (M := fine l M)
  let k := Ward.Path.corner l (M := M)
  have a : dist (k (project l x)) (f x) ≤ 3 := distance_corner l x.get
  have b : dist (f y) (k (project l y)) ≤ 3 := by
    rw [dist_comm]
    exact distance_corner l y.get
  have e : dist (f x) (f y) = 1/l.val * dist x y := by
    rw [one_div]
    exact Ward.Path.scaled (ratio_pos l).le _ _
  rw [← (Ward.Path.isometry l M).dist_eq (project l x) (project l y)]
  exact (dist_triangle4 _ (f x) (f y) _).trans (by
    change dist (k _) _ + _ + dist _ (k _) ≤ _
    linarith)

def positions (a : Letter l M J) := (points q a).image (project l)
def size (a : Letter l M J) := distanceCost q a + 6
def root (x : Free l M) := locate (cellOf x)
def place := project l ∘ q
def origin (i : RootIndex l M) := parent l M (home l M i)
def sep (x : Free l M) (i : RootIndex l M) :=
  dist (root x) (locate (origin i))

lemma size_nn (a : Letter l M J) : 0 ≤ size q a :=
  add_nonneg (nonneg q a) (by norm_num)

lemma slots (a : Letter l M J) (j : J) (h : j ∈ (external a).support) :
    place q j ∈ positions q a := mem_image_of_mem _ (slot_positions q a j h)

lemma contains (a : Letter l M J) (x : Free l M) (h : x ∈ (input s q G).S a) :
    root x ∈ positions q a := mem_image_of_mem _ (links s q G a x h)

lemma cover (a : Letter l M J) :
    ∀ y ∈ positions q a, ∀ z ∈ positions q a, dist y z ≤ size q a := by
  intro y hy z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact (estimate u v).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (covers q a u hu v hv) (show (0:ℝ) ≤ 1/l.val by positivity)) _)

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
