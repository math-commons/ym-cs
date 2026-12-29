import LoopTimeChargeEdges
/-!
# Independent link gradients on the unsealed time line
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
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {G : Type} [Group G] {n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable [ν.IsHaarMeasure]

lemma inc (a : G) {B : (Fin n → G) → ℂ} (u : Continuous B) :
    (∫ z, B (edges (Fin.cons a z)) ∂(iid ν n)) = ∫ z, B z ∂(iid ν n) := by
  induction n generalizing a with
  | zero =>
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg B (Subsingleton.elim _ _)
  | succ n ih =>
    have c : Continuous (fun z : Fin (n+1) → G => B (edges (Fin.cons a z))) :=
      u.comp (edges_cont.comp (cons_cont.comp (continuous_const.prodMk continuous_id)))
    rw [head ν c,head ν u,← integral_mul_left_eq_self
      (fun b => ∫ y, B (Fin.cons b y) ∂(iid ν n)) a⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    simp_rw [edges_cons]
    exact ih b (B:=fun y => B (Fin.cons (a⁻¹*b) y))
      (u.comp (cons_cont.comp (continuous_const.prodMk continuous_id)))



lemma gradient {B : G → (Fin n → G) → ℂ} (u : Continuous B.uncurry) :
    (∫ z, B (z 0) (edges z) ∂(iid ν (n+1))) = ∫ a, ∫ y, B a y ∂(iid ν n) ∂ν := by
  rw [head ν (B:=fun z => B (z 0) (edges z))
    (u.comp ((continuous_apply 0).prodMk edges_cont))]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [Fin.cons_zero]
  exact inc ν b (B:=B b) (u.comp (continuous_const.prodMk continuous_id))

end Charge

#print axioms Charge.inc
#print axioms Charge.gradient

end YMCS.Torus.WilsonLoop.Time
