import SchurCalibrate
/-!
# A continuous linear Gaussian reconstruction for each solved compact history step
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))

lemma asSpace_smul (r : ℝ) (y : Fields M) : asSpace (r • y) = r • asSpace y := rfl

lemma low_scalar (r : ℝ) (y : Fields M) : lowLift B (r • y) = r • lowLift B y := by
  change filled (response B (asSpace (r • y))) = r • filled (response B (asSpace y))
  rw [asSpace_smul,map_smul]
  funext i x j
  simp only [filled,fill_scale]
  rfl

lemma high_scalar (r : ℝ) (z : Space2 l M) : highLift W (r • z) = r • highLift W z := by
  rw [high_offset,high_offset,Slice.offset,Slice.offset,WithLp.toLp_ofLp,WithLp.toLp_ofLp,
    map_smul,smul_comm (Real.sqrt (l.val/β)) r]
  funext i x j
  simp only [filled,fill_scale,Pi.smul_apply]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def combine (J : E →L[ℝ] Fields M) :
    WithLp 2 (E × Space2 l M) →L[ℝ] Fields (fine l M) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => lowLift B (J z.ofLp.1) + highLift W z.ofLp.2
    map_add' := by
      intro x y
      change lowLift B (J (x.ofLp.1 + y.ofLp.1)) + highLift W (x.ofLp.2 + y.ofLp.2) = _
      rw [map_add,map_add,map_add]
      abel
    map_smul' := by
      intro r x
      change lowLift B (J (r • x.ofLp.1)) + highLift W (r • x.ofLp.2) = r • _
      rw [map_smul,low_scalar,high_scalar,smul_add] }

include old ht in
theorem extend (J : E →L[ℝ] Fields M)
    (a : Ladder (metric (β/l.val) (Schur.step l M τ C)) J) :
    Ladder (metric β C) (combine B W J) :=
  Ladder.step (compact_match B old ht W) (Split.product E (Space2 l M)) a

#print axioms asSpace_smul
#print axioms low_scalar
#print axioms high_scalar
#print axioms combine
#print axioms extend

end YMCS.Curvature.Block
