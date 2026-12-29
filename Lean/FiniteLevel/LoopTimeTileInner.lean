import LoopTimeTileOper
/-!
# The time-zero expectation and Gram limit in the full dynamical space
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

omit [f.NeBot] in
lemma single (r : ℕ) : ⟪A.vacuum,A.M r A.vacuum⟫_ℂ = S [(0,r)] := by
  rw [Model.vacuum,A.insert,A.basis.inner]; rfl

omit [f.NeBot] in
lemma pair (r t : ℕ) : ⟪A.M r A.vacuum,A.M t A.vacuum⟫_ℂ = S [(0,r),(0,t)] := by
  rw [Model.vacuum,A.insert,A.insert,A.basis.inner]
  simp [overlap,History.mark,put,reverse,retime,History.empty]

include h in
omit [f.NeBot] in
lemma single_limit (r : ℕ) :
    Tendsto (fun i => expectation (G.beta i) l (G.loops i r).value) f
      (𝓝 ⟪A.vacuum,A.M r A.vacuum⟫_ℂ) := by
  rw [single]
  refine (h.all [(0,r)]).congr (fun i => ?_)
  unfold Grid.thermal Grid.sample moment
  refine congrArg _ (funext fun U => ?_)
  simp [retime,Grid.round,insertion_zero]

include h in
omit [f.NeBot] in
lemma pair_limit (r t : ℕ) :
    Tendsto (fun i => expectation (G.beta i) l
      (fun U => (G.loops i r).value U * (G.loops i t).value U)) f
      (𝓝 ⟪A.M r A.vacuum,A.M t A.vacuum⟫_ℂ) := by
  rw [pair]
  refine (h.all [(0,r),(0,t)]).congr (fun i => ?_)
  unfold Grid.thermal Grid.sample moment
  refine congrArg _ (funext fun U => ?_)
  simp [retime,Grid.round,insertion_zero]

end Tile

#print axioms Tile.single
#print axioms Tile.pair
#print axioms Tile.single_limit
#print axioms Tile.pair_limit

end YMCS.Torus.WilsonLoop.Time
