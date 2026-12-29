import SchurSequence
import LocalJetAnalytic
/-!
# Read the exact derivative and whitened form of an accepted layer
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

theorem transfer_form {F G : Space2 l M → ℝ} (w : Form F) (e : F =ᶠ[𝓝 0] G) :
    ∃ v : Form G, v.op = w.op := by
  refine ⟨⟨w.op,w.symm,w.positive,?_⟩,rfl⟩
  intro x
  have a : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ)
      ((ray_linear x).continuousAt.tendsto))
  apply (w.second x).congr'
  filter_upwards [a.eventually e] with y hy
  rw [hy,e.self_of_nhds]

include h in
theorem accepted_low : lowLift E = lowLift B := by
  have p : selected E =ᶠ[𝓝 0] selected B := by
    filter_upwards [lifting.eventually h.centers] with a ha
    rw [selected,selected,ha]
  unfold lowLift Slice.response
  simp only [p.fderiv_eq]

include h in
theorem accepted_high (W : CoreForm E t 0) :
    ∃ v : Form (Slice.bare l M τ (normalizedAction β A) 1 1), v.op = W.op := by
  refine transfer_form W ?_
  rw [Continuation.exp_zero,center_one]
  filter_upwards [(at_displaced (l := l) (M := M) 1).eventually h.action] with x hx
  rw [Slice.bare,Slice.bare,normalizedAction,normalizedAction,hx]

#print axioms transfer_form
#print axioms accepted_low
#print axioms accepted_high

end YMCS.Curvature.Block
