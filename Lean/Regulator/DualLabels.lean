import PhysicalSupports
import MaskBudget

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

abbrev Key (l : ℕ+) (M : Shape) (J : Type) := (Slot l M ⊕ J) →₀ ℕ
abbrev Source (l : ℕ+) (M : Shape) (J : Type) := RootIndex l M → A (Key l M J)
def high (n : Key l M J) := (Finsupp.sumFinsuppEquivProdFinsupp n).1
def low (n : Key l M J) := (Finsupp.sumFinsuppEquivProdFinsupp n).2

abbrev Letter (l : ℕ+) (M : Shape) (J : Type) :=
  {a : RootIndex l M × Key l M J // surplus a.1 < deg (high a.2)}

def dropLow (a : Letter l M J) : Label l M :=
  ⟨(a.val.1,high a.val.2),a.property⟩

def mark := Sum.elim (markAt l M) q
def whereAt := fun j => resize (1/(l.val:ℝ)) (q j)

def region (i : RootIndex l M) (n : Key l M J) :=
  {locate (home l M i)} ∪ mark q '' (n.support : Set (Slot l M ⊕ J))

def toll (i : RootIndex l M) :=
  w (mark q) s.disk.data.pos.le {locate (home l M i)}

structure Anchors (C : ℝ) (G : Source l M J) : Prop where
  price : ∀ i, cost (toll s q i) (G i) ≤ C
  starts : ∀ i n, deg (high n) ≤ surplus i → entry n (G i) = 0

lemma high_present (i : RootIndex l M) (n : Key l M J) {x : Free l M}
    (h : x ∈ supportAt (high n)) : locate x.val.1 ∈ region q i n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  refine Or.inr ⟨Sum.inl j,?_,rfl⟩
  exact Finsupp.mem_support_iff.mpr (by
    rw [← Finsupp.fst_sumFinsuppEquivProdFinsupp]
    exact Finsupp.mem_support_iff.mp hj)

lemma low_present (i : RootIndex l M) (n : Key l M J) {j : J}
    (h : j ∈ (low n).support) : q j ∈ region q i n := by
  refine Or.inr ⟨Sum.inr j,?_,rfl⟩
  exact Finsupp.mem_support_iff.mpr (by
    rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp]
    exact Finsupp.mem_support_iff.mp h)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
