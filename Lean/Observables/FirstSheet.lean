import Descent4G

/-!
# The four-dimensional difference operator on the installed Wilson minimizer
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Finset Matrix YM.Exterior YM.Precision YM.Bloch YM.Next.Free
open YM.Next.Free.YMCSComparison YM.RG
open scoped Classical
variable {c f n l : ℕ+}


lemma push_curl (K₀ : KernelChoices) (P : Flight 4 4) {c f : ℕ+} (hc : f.val = c.val * P.L.val) :
    let k := K₀.penalty
    let g := P.visitRatio hc
    d 1 f * installed g (P.duo k).A0 = installed g (Flight.psi k P) * d 1 c := by
  obtain ⟨_,_,_,_,h⟩ := physical_face_rows K₀
  exact (h P hc).2.1

theorem first_rows (K₀ : KernelChoices) :
    ∃ μ D : ℝ, 0 < μ ∧ 0 < D ∧
    ∀ (P : Flight 4 4) {c f : ℕ+} (hc : f.val = c.val * P.L.val) (u : YM.Axis),
    let k := K₀.penalty
    let g := P.visitRatio hc
    let A := installed g (P.duo k).A0
    let R := installed g (Flight.groundPsi k P [u])
    motion (TypeFace 2) f [u] * (d 1 f * A) = R * (motion (TypeFace 2) c [u] * d 1 c) ∧
      ∀ x : Body 2 f, (∑ y : Body 2 c, crossW g μ x.1 y.1 * ‖R x y‖) ≤
        D / (P.L.val : ℝ)^3 := by
  let k := K₀.penalty
  have hk := K₀.penalty_pos
  obtain ⟨μ,C,hμ,hC,h⟩ := Flight.stockroom k hk (le_refl 4) (le_refl 4)
  let m : ℝ := Fintype.card (TypeFace 2)
  refine ⟨μ,Real.exp μ*(m*C)+1,hμ,by unfold m;positivity,?_⟩
  intro P c f hc u
  constructor
  · rw [push_curl K₀ P hc,← Matrix.mul_assoc,Flight.refund_period k hk
      (le_refl 4) P hc [u] (by simp),Matrix.mul_assoc]
  intro x
  have e := h P [u] (by simp)
  refine (cross_sprawl (P.visitRatio hc) (R:=Flight.groundPsi k P [u]) hμ.le e x).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

#print axioms push_curl
#print axioms first_rows

end YMCS.Descent.First
