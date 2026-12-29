import LoopTimeTileCyclic
/-!
# Replacement in any Wilson function at its first or last observation date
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

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable {I : Type} {G : Grid I} {f : Filter I} {x : ∀ i, Plane.Base (G.box i)}
variable {a b : I → ℕ} {r t : ℕ} {Q : ProbabilityMeasure TraceBox}

variable [f.NeBot] [CompleteSpace E] (p : G.Spacing f) (h : G.HasLimit f l S) (A : Model S E)

def Edge (v : ℝ) (w : Tape ℝ) : Prop :=
  (∀ q ∈ w, v ≤ q.1) ∨ (∀ q ∈ w, q.1 ≤ v)

omit [f.NeBot] in
theorem outer (v : ℝ) (w : Tape ℝ) (e : Edge v w) :
    ∃ L : E → ℂ, L A.vacuum = S w ∧ ∀ i, L (A.M i A.vacuum) = S ((v,i)::w) := by
  have d (i) : S ((0,i)::move (-v) w) = S ((v,i)::w) := by
    simpa only [move,retime_cons,add_neg_cancel] using A.law.stationary ((v,i)::w) (-v)
  rcases e with y|y
  · have a : ∀ q ∈ move (-v) w, 0 ≤ q.1 := by
      intro q b
      obtain ⟨m,u,rfl⟩ := List.mem_map.mp b
      exact sub_nonneg.mpr (y m u)
    let z : History := ⟨_,a⟩
    refine ⟨fun X => ⟪X,A.state z⟫_ℂ,?_,?_⟩
    · simp only [Model.vacuum,A.basis.inner]
      exact A.law.stationary w (-v)
    intro i
    simp only [Model.vacuum,A.insert,A.basis.inner]
    simpa only [overlap,History.mark,History.empty,put,reverse,retime_cons,neg_zero,
      List.cons_append,z,retime,List.map_cons,List.map_nil,List.nil_append] using d i
  have a : ∀ q ∈ reverse (move (-v) w), 0 ≤ q.1 := by
    intro q b
    obtain ⟨m,u,rfl⟩ := List.mem_map.mp b
    obtain ⟨m,r,rfl⟩ := List.mem_map.mp u
    exact neg_nonneg.mpr (sub_nonpos.mpr (y m r))
  let z : History := ⟨_,a⟩
  refine ⟨fun X => ⟪A.state z,X⟫_ℂ,?_,?_⟩
  · simp only [Model.vacuum,A.basis.inner,overlap]
    simp only [z,reverse_reverse,History.empty,List.append_nil,A.law.stationary]
  intro i
  simp only [Model.vacuum,A.insert,A.basis.inner,overlap]
  simp only [z,reverse_reverse,History.mark,History.empty,put]
  exact (A.law.perm (List.perm_append_comm)).trans (d i)

include p h
theorem replace (z : Nearby G f r t) (v : ℝ) (w : Tape ℝ) (e : Edge v w) :
    S ((v,r)::w) = S ((v,t)::w) := by
  obtain ⟨H,i,j,d,⟨A⟩⟩ := h.euclidean.reconstruct
  obtain ⟨L,_,q⟩ := outer A v w e
  rw [← q,← q,same_vector p h A z]

theorem erase (u : Small G f a b)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i))
    (v : ℝ) (w : Tape ℝ) (e : Edge v w) : S ((v,r)::w) = S w := by
  obtain ⟨H,i,j,d,⟨A⟩⟩ := h.euclidean.reconstruct
  obtain ⟨L,m,q⟩ := outer A v w e
  rw [← q,← m,vacuum p h A u z]

end Tile

#print axioms Tile.outer
#print axioms Tile.replace
#print axioms Tile.erase

end YMCS.Torus.WilsonLoop.Time
