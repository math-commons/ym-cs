import LevelDualBlend
/-!
# Linear combination of two angular representations with the correct row cost
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
variable {γ : Type} [Fintype γ] (U : Input ι γ r) (z : ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {L H : Modes l M → ℂ} {κ b R : ℝ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
lemma field_scale (q Y : Vec ι) : field (z • q) Y = z * field q Y := by
  simp [field,Cut.dot,mul_sum,mul_assoc]

theorem Represents.mix (hr : 0 < r) (f : Represents κ r L) (g : Represents b r H)
    (k : κ + ‖z‖*b ≤ ε) : Represents ε r (fun x => L x + z * H x) := by
  obtain ⟨A,_,V,w,c,e,t,h⟩ := f
  obtain ⟨D,_,W,y,d,v,u,j⟩ := g
  refine ⟨A ⊕ D,inferInstance,blend V W z,w + z • y,c+z*d,?_,?_,?_⟩
  · intro i
    rw [blend_bill]
    exact (add_le_add (e i) (mul_le_mul_of_nonneg_left (v i) (norm_nonneg z))).trans k
  · apply (norm_add_le _ _).trans
    rw [norm_smul]
    refine (add_le_add t (mul_le_mul_of_nonneg_left u (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right k hr.le
  intro x hx
  change L x + z * H x = _
  rw [eval_blend,field_add,field_scale,h x hx,j x hx]
  ring

#print axioms Represents.mix

end Source

end YMCS.Level.PureGuard
