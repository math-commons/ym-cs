import SchurLayerRay
/-!
# Derivative of a moving tree displacement using the compact group product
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
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : YMCS.Torus.Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c b ε δ η γ D : ℝ} {J : Comparison.Laws (fine l M)} {U : Comparison.Window l M}
    {hs : 0 ≤ Comparison.heat τ ε} (h : LayerCut t c b ε δ η γ D B E J U hs)

open scoped ContDiff
open Germ

theorem shift_ray {Z : ℝ → Space2 l M} {z : Space2 l M}
    (zero : Z 0 = 0) (d : HasDerivAt Z z 0) :
    atIdentity (fun s => displace l M 1 (Z s).ofLp) (vel (fill z)) := by
  have a : FieldAt (fun X : Space2 l M => displace l M 1 X.ofLp) 0 :=
    field_displaced (fun _ _ _ => contDiffAt_const) contDiffAt_id
  intro e
  refine ⟨by simp only [zero,WithLp.ofLp_zero,still]; rfl,fun i j => ?_⟩
  let f (X : Space2 l M) := (displace l M 1 X.ofLp e).val i j
  have h : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((a e i j).differentiableAt (by simp)).hasFDerivAt
  have y : HasFDerivAt f (fderiv ℝ f 0) (Z 0) := by rwa [zero]
  have q : HasDerivAt (fun a : ℝ => f (a • z)) (fderiv ℝ f 0 z) 0 :=
    h.comp_hasDerivAt_of_eq 0 (ray_linear z) (zero_smul _ z).symm
  have r := q.unique ((displaced_jet z e).2 i j)
  rw [← r]
  exact y.comp_hasDerivAt 0 d

theorem variable_perturb {V : ℝ → YMCS.Torus.Field (fine l M)}
    {v : Tangent (fine l M)} (m : atIdentity V v) {Z : ℝ → Space2 l M} {z : Space2 l M}
    (zero : Z 0 = 0) (d : HasDerivAt Z z 0) :
    atIdentity (fun s => displace l M (V s) (Z s).ofLp) (v + vel (fill z)) := by
  intro e
  have r := Prediction.prod (shift_ray zero d e) (m e)
  have same (s : ℝ) : (displace l M (V s) (Z s).ofLp e).val =
      (displace l M 1 (Z s).ofLp e).val * (V s e).val := by
    by_cases h : marked l M e <;> simp [displace,h]
  simp only [same,Pi.add_apply,add_comm (v e)]
  exact r

#print axioms shift_ray
#print axioms variable_perturb

end YMCS.Curvature.Block
