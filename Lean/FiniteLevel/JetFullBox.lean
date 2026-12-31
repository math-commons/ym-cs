import JetFullRead
import JetQuadraticRay
/-!
# Read the pure quadratic phase on the entire finite high box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

lemma rescale_trial (F : (ι → Colour.Triple) → ℝ) {c A : ℝ} (hc : 0 < c)
    (t : Tendsto (trial F (c • X)) (𝓝[≠] 0) (𝓝 (c^2*A))) :
    Tendsto (trial F X) (𝓝[≠] 0) (𝓝 A) := by
  have s : Tendsto (fun r : ℝ => r/c) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have e : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using e.div_const c,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h
    exact div_ne_zero h hc.ne'
  have e := (t.comp s).div_const (c^2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne')] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r h
  have n : r ≠ 0 := h
  simp only [Function.comp_apply,trial,smul_smul,div_mul_cancel₀ _ hc.ne']
  field_simp

variable [LinearOrder ι] [Fintype ι] (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
    (u : linearCoords V)
include hv row u

theorem full_box (h : ∀ i, ‖X i‖ ≤ P.δ/P.t) (F : (ι → Colour.Triple) → ℝ)
    (ok : ∀ Y, pulse univ Y → ‖bulk V P v Y‖ ≤ 1 → F Y = (bulk V P v Y).im) :
    Tendsto (trial F X) (𝓝[≠] 0) (𝓝 (quadratic V P v X).im) := by
  let c := P.t/P.δ
  have e := unit_scaled P X h
  have r := local_read V P v _ e hv row u F ok
  have s : ∀ i, Input.clip P ((c • X) i) = c • Input.clip P (X i) := by
    intro i
    rw [clip_eq P _ e,clip_in P X h]
    rfl
  rw [homogeneous V P v X u s,← Complex.ofReal_pow,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at r
  exact rescale_trial X F (div_pos P.tp (P.tp.trans_le P.td)) r

#print axioms full_box
end YMCS.Curvature.Jet.Sparse
end
