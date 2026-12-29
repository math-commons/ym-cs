import SchurLayerFrame
import EnvelopeResponse
/-!
# Link velocity of an accepted center followed by its true high offset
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

theorem center_ray (B : Branch l M β τ A)
    (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (v : Space M) :
    atIdentity (fun s : ℝ => B.center (lift (s • v)))
      (vel (fill (Slice.response B v))) := by
  obtain ⟨o,r,m,_⟩ := Slice.data old
  have d := (stationary_branch B r o ht m).1.differentiableAt (by simp)
  have b : HasDerivAt (fun t : ℝ => selected B (t • v)) (Slice.response B v) 0 := by
    have b₀ : HasFDerivAt (selected B) (Slice.response B) ((0:ℝ) • v) := by
      simpa only [zero_smul,Slice.response] using d.hasFDerivAt
    exact b₀.comp_hasDerivAt 0 (ray_linear v)
  have a := filled_jet (g := fun t : ℝ => selected B (t • v))
    (by rw [zero_smul,selected_zero]) b

  have z := lift_jet (x := fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  have p : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear v).continuousAt.tendsto
  have e := p.eventually (selected_point B)
  have w : atIdentity (fun t : ℝ => B.center (lift (t • v))) (vel (fill (Slice.response B v))) := by
    intro j
    refine ⟨?_,fun a₁ a₂ => ((a j).2 a₁ a₂).congr_of_eventuallyEq ?_⟩
    · simpa only [← e.self_of_nhds] using (a j).1
    filter_upwards [e] with t g using by rw [g]
  exact w

include h in
theorem accepted_ray (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (v : Space M) :
    atIdentity (fun s : ℝ => E.center (lift (s • v)))
      (vel (fill (Slice.response B v))) := by
  have r := center_ray B old ht v
  have z := lift_jet (x := fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  have e := (identity_limit z).eventually h.centers
  intro j
  refine ⟨?_,fun i k => ((r j).2 i k).congr_of_eventuallyEq ?_⟩
  · simpa only [e.self_of_nhds] using (r j).1
  filter_upwards [e] with s g using by rw [g]

theorem perturb_ray {V : ℝ → YMCS.Torus.Field (fine l M)}
    {v : Tangent (fine l M)} (m : atIdentity V v) (z : Space2 l M) :
    atIdentity (fun s : ℝ => displace l M (V s) (s • z).ofLp) (v + vel (fill z)) := by
  intro e
  have d := Prediction.prod (displaced_jet z e) (m e)
  have same (s : ℝ) : (displace l M (V s) (s • z).ofLp e).val =
      (displace l M 1 (s • z).ofLp e).val * (V s e).val := by
    by_cases h : marked l M e <;> simp [displace,h]
  simp only [same,Pi.add_apply,add_comm (v e)]
  exact d

#print axioms center_ray
#print axioms accepted_ray
#print axioms perturb_ray

end YMCS.Curvature.Block
