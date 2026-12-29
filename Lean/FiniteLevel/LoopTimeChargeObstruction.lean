import LoopTimeChargeShrink
/-!
# An asymptotically orthogonal sequence with a norm floor precludes finite dimension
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

omit [CompleteSpace E] in
lemma compactness_obstruction (w : ℕ → E) (p : ∀ᶠ m in atTop, 1/2 ≤ ‖w m‖^2)
    (u : ∀ n, Tendsto (fun m => ⟪w n,w m⟫_ℂ) atTop (𝓝 0)) :
    ¬FiniteDimensional ℂ E := by
  intro hd
  haveI := FiniteDimensional.proper ℂ E
  obtain ⟨y,_,φ,hφ,b⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (x:=fun n => shrink (w n)) (fun n => shrink_bounded _)
  have zy (n : ℕ) : ⟪w n,y⟫_ℂ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.inner b)
      ((shrink_inner (w n) (u n)).comp hφ.tendsto_atTop)
  have g : ⟪y,y⟫_ℂ = 0 := by
    refine tendsto_nhds_unique (b.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun m => ?_)
    simp [shrink,inner_smul_left,zy]
  have c : 1/3 ≤ ‖y‖ := by
    refine ge_of_tendsto b.norm ?_
    filter_upwards [hφ.tendsto_atTop.eventually p] with m r
    exact shrink_nontrivial _ r
  rw [inner_self_eq_zero.mp g,norm_zero] at c
  norm_num at c

end Charge

#print axioms Charge.compactness_obstruction

end YMCS.Torus.WilsonLoop.Time
