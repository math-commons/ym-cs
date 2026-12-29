import SchurHarmonic
/-!
# Choosing a zero-mean terminal representative without changing any Schur readout
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : E →L[ℝ] Fields M}
variable {C : Schur.Cov M}

def ground (M : Shape) : Fields M →L[ℝ] Fields M := LinearMap.toContinuousLinearMap {
  toFun := fun x c y i => x c y i - mean x c i
  map_add' := by
    intro a b
    funext c y i
    simp only [Pi.add_apply,mean_add]
    ring
  map_smul' := by
    intro r a
    funext c y i
    simp only [Pi.smul_apply,smul_eq_mul,mean_smul,RingHom.id_apply]
    ring }

lemma mean_ground (a : Fields M) (c i : Axis) : mean (ground M a) c i = 0 := by
  have g (x : Site M) : ground M a c x i = a c x i - mean a c i := rfl
  rw [mean]
  simp only [g, sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,mean]
  rw [mul_div_cancel₀ _ (by positivity : (Fintype.card (Site M):ℝ) ≠ 0),sub_self,zero_div]

lemma ground_same (p : Schur.Positive C) (a : Fields M) :
    Same (metric β C) (ground M a) a := by
  apply metric_same p
  intro c
  funext x i j
  have g (x : Site M) (u : Axis) : ground M a c x u = a c x u - mean a c u := rfl
  simp only [curl,angle,g,Complex.ofReal_sub]
  ring

def anchored (β : ℝ) (C : Schur.Cov M) : Terminal β C →L[ℝ] Fields M :=
  (ground M).comp (terminal β C)

theorem anchored_ladder (p : Schur.Positive C) :
    Ladder (metric β C) (anchored β C) := by
  refine Ladder.stop ?_ ?_
  · intro x
    refine ⟨(feature β C).rangeRestrict x, (ground_same p (terminal β C ((feature β C).rangeRestrict x))).trans ?_⟩
    intro y
    rw [← feature_metric p,← feature_metric p,terminal_feature]
    rfl
  intro x y
  rw [anchored, ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ground_same p,(metric_energy p).symm,ground_same p,
    (metric_energy p).symm,terminal_iso p]

theorem anchored_balanced (ht : 0 < τ) : Balanced (M:=M) (E:=↥(Terminal β C)) τ β (anchored β C) := by
  intro z c i
  rw [anchored,ContinuousLinearMap.comp_apply,mean_ground]
  rw [sq,zero_mul,mul_zero]
  positivity

#print axioms mean_ground
#print axioms ground_same
#print axioms anchored_ladder
#print axioms anchored_balanced

end YMCS.Curvature.Block
