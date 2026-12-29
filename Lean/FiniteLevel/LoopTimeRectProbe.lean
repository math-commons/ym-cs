import LoopTimeRectGuard
/-!
# Short-box clover moments along the same iterated physical limit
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle

open BoxControl (cut full arm)
open InfiniteBox (periods shortPeriods large)
open Corridor (Cutoff doubled_test)

def brief (i : Index) (p : 0 < i.1) : Box where
  shape := short i.2 i.1
  mesh := i.2
  half := cut i.2 (3*i.1)
  split := LengthChange.count (BoxControl.full i.2 (large i.1)) (BoxControl.full i.2 (large i.1)) _ _
  even := sheet_even _ (by unfold large;omega) (by omega)

def probe (l : ℕ) {m : ℕ} (D : Plan m) (X : Coordinates m) (i : Index) :=
  Torus.moment i.2.a (beta 1 i.2.a) l i.2.ref D.labels
    (lattice (short i.2 i.1) X i.2)

theorem probe_limit {r m : ℕ} (s : Scalar l r) {D : Plan m} {X : Coordinates m}
    (p : Function.Injective D.pos) (h : InfiniteBox.Tracks D X) :
    Tendsto (probe l D X) tower (𝓝 (InfiniteBox.plane l D)) := by
  refine iter_limit ?_ (InfiniteBox.limit s p InfiniteBox.short_boxes)
  filter_upwards [InfiniteBox.short_clear p,eventually_gt_atTop 0] with n x q
  have g : 0 < large n := by unfold large; omega
  exact InfiniteBox.placed_limit l x
    (G:=Shell.Unpaired.rectangle (arm (show 0 < 3*n by omega)) (arm g) (arm g))
    (Shell.Unpaired.rect_limit _ _ _ BoxControl.shrinks) (fun _ => rfl) (fun _ => rfl) h

def diagonal (v : Local) (l : ℕ) (i : Index) :=
  InfiniteBox.sign v.source.data * probe l (InfiniteBox.pair v.source.data v.source.data)
    (fun w => Corridor.twice (v.sites w)) i

lemma diagonal_limit {r : ℕ} (s : Scalar l r) (v : Local) :
    Tendsto (diagonal v l) tower (𝓝 (InfiniteBox.kernel l v.source v.source)) := by
  have x : InfiniteBox.Tracks (InfiniteBox.pair v.source.data v.source.data)
      (fun w => Corridor.twice (v.sites w)) := by
    rw [Corridor.twice_sites]
    exact InfiniteBox.tracks_pair v.tracks (v.offset (-1)).tracks
  exact (probe_limit s (InfiniteBox.pair_inj v.source.upper v.source.upper) x).const_mul _

lemma value_diagonal (v : Local) (l : ℕ) (i : Index) (p : 0 < i.1) :
    site l (brief i p) (evaluate v l (brief i p)) (evaluate v l (brief i p)) =
      diagonal v l i := by
  have h (b : Box) : site l b (evaluate v l b) (evaluate v l b) =
      expectation (beta 1 b.mesh.a) (l:ℤ) (twin (look l b v.source.data (v.sites b.mesh))) := rfl
  rw [h]
  rw [look_twin]
  unfold diagonal
  unfold probe Torus.moment
  rw [← Shell.LocalPhase.expect_factor]
  apply congrArg (expectation (beta 1 i.2.a) (l:ℤ))
  funext U
  rw [Pi.smul_apply,smul_eq_mul]
  rfl

end Rectangle
end Mixed

#print axioms Mixed.Rectangle.brief
#print axioms Mixed.Rectangle.probe_limit
#print axioms Mixed.Rectangle.diagonal_limit
#print axioms Mixed.Rectangle.value_diagonal

end YMCS.Torus.WilsonLoop.Time
