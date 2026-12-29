import SchurStaged
/-!
# A linear section of curvature with noise cost equal to the bare action
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}

def curlProbe (A : Config L) : Probe L :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => form B A
    map_add' := fun B D => (curl_energy L).add B D A
    map_smul' := fun r B => form_scale_left r B A }

lemma curl_source (A : Config L) : onCurls (curlProbe A) := by
  intro B h
  change form B A = 0
  simp [form, Fourier.energy,h _ _ _ _]

def whiten (L : ℕ+) : Config L →L[ℝ] Noise L :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => source (curlProbe A)
    map_add' := by
      intro A B
      apply ext_inner_right ℝ
      intro v
      rw [inner_add_left,← projected,← projected,← projected]
      change form _ (A+B) = form _ A + form _ B
      rw [(curl_energy L).symm, (curl_energy L).add,(curl_energy L).symm A,(curl_energy L).symm B]
    map_smul' := by
      intro r A
      apply ext_inner_right ℝ
      intro v
      simp only [RingHom.id_apply,real_inner_smul_left,← projected]
      exact form_scale r _ A }

theorem whiten_same (A : Config L) :
    Same form (link L (whiten L A)) A := fun B => represent (curl_source A) B

theorem whiten_flat (A : Config L) : flat (link L (whiten L A)-A) :=
  unique_modulo (whiten_same A)

theorem whiten_exact (A : Config L) : ‖whiten L A‖^2 = form A A := by
  change ‖source (curlProbe A)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← projected]
  change form (link L (whiten L A)) A = form A A
  rw [(curl_energy L).symm, whiten_same]

theorem link_norm (x : Point L) (a : Axis) (c : Fourier.Color) :
    ‖linkVector L c x a‖^2 = scalar (0:Point L) := by
  rw [← real_inner_self_eq_norm_sq, link_inner]
  simp

#print axioms curl_source
#print axioms whiten_same
#print axioms whiten_flat
#print axioms whiten_exact
#print axioms link_norm

end YMCS.Curvature.Block
