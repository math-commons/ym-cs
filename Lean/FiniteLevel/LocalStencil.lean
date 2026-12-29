import LocalGrowth
/-!
# Read one physical word by restricting the observation of all eight copies
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
abbrev slots (m : ℕ) := Fintype.card (↥CapSignal.corners × Fin m)

lemma count (m : ℕ) : slots m = 8*m := by
  simp [slots,CapSignal.corners,Vertex,Axis]

def order (m : ℕ) := (Fintype.equivFin (↥CapSignal.corners × Fin m)).symm

def labels (P : Plan m) : Fin (slots m) → Torus.Label :=
  fun j => P.labels (order m j).2

def points (P : Plan m) (c : Free.Span) :=
  stencil P (Free.cube c) (InfiniteBox.index (order m))

lemma separated_all (v : Valid P) (f : Free.Fits P c) :
    points P c ∈ separated (slots m) := by
  have a : Function.Injective (InfiniteBox.index (order m)) := fun _ _ e =>
    (order m).injective (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (congrArg (@Prod.snd Vertex (Fin m)) e))
  exact stencil_ok (f.inside v) a

def origin (m : ℕ) (j : Fin m) : Fin (slots m) :=
  (order m).symm (⟨base,mem_univ _⟩,j)

def first (o : Observation 1 (slots m)) : Observation 1 m :=
  ⟨o.grid,o.node ∘ origin m,o.turns ∘ origin m⟩

lemma restrict_point (P : Plan m) (c : Free.Span) (j : Fin m) :
    (points P c).2 (origin m j) = (location P (Free.cube c)).2 j := by
  funext i
  simp [points,stencil,origin,posAt,InfiniteBox.index,base,location]

theorem restrict_tracks {O : ℕ → Observation 1 (slots m)}
    (h : CapSignal.tracks (points P c) O) :
    CapSignal.tracks (location P (Free.cube c)) (first ∘ O) := by
  refine ⟨h.1,?_⟩
  have b : Tendsto (fun i => (sample (first (O i))).2) atTop
      (𝓝 (location P (Free.cube c)).2) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    rw [← restrict_point]
    exact tendsto_pi_nhds.mp h.2.snd_nhds.snd_nhds (origin m j)
  exact h.2.fst_nhds.prodMk_nhds (h.2.snd_nhds.fst_nhds.prodMk_nhds b)

#print axioms count
#print axioms separated_all
#print axioms restrict_point
#print axioms restrict_tracks

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
