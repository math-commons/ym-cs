import TiltPacket
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {u v ξ x y : ℂ} {ε δ : ℝ} {d : ℕ}

lemma phase (p : x ≠ 0) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ x = ξ * exp (Real.log ‖x‖) := by
  have h := norm_pos_iff.mpr p
  refine ⟨x/‖x‖,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_self h.ne']
  rw [← ofReal_exp,Real.exp_log h,div_mul_cancel₀ _ (ofReal_ne_zero.mpr h.ne')]

variable {X : Type} [TopologicalSpace X] {f g : X → ℂ}

/-- Track the *same* phase at every point in a topological family. -/
def Lifted (ξ : ℂ) (ε : ℝ) (f g : X → ℂ) :=
  ∃ e : X → ℂ, Continuous e ∧ ∀ x, ‖e x‖ ≤ ε ∧ f x = g x * ξ * exp (e x)

lemma Lifted.scaled (a : Lifted ξ ε f g) (w : X → ℂ) :
    Lifted ξ ε (fun i => w i*f i) (fun i => w i*g i) := by
  obtain ⟨e,c,p⟩ := a
  refine ⟨e,c,fun i => ⟨(p i).1,?_⟩⟩
  dsimp only
  rw [(p i).2]
  ring

lemma Lifted.raise (a : Lifted ξ ε f g) (p : ε ≤ δ) :
    Lifted ξ δ f g := by
  obtain ⟨e,c,h⟩ := a
  exact ⟨e,c,fun i => ⟨(h i).1.trans p,(h i).2⟩⟩

lemma strip (p : x ≠ 0) (q : y ≠ 0) (b : |Real.log ‖y‖-Real.log ‖x‖| ≤ δ) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f g : X → ℂ),
      Lifted 1 ε (fun i => x*f i) (fun i => y*g i) → Lifted ξ (δ+ε) f g := by
  obtain ⟨ξ,h,c⟩ := phase (div_ne_zero q p)
  have a : ‖(Real.log ‖y/x‖:ℂ)‖ ≤ δ := by
    rw [norm_real,Real.norm_eq_abs,norm_div,Real.log_div (norm_ne_zero_iff.mpr q)
      (norm_ne_zero_iff.mpr p)]
    exact b
  refine ⟨ξ,h,?_⟩
  rintro f g ⟨e,w,r⟩
  refine ⟨_,continuous_const.add w,fun i => ⟨(norm_add_le ..).trans (add_le_add a (r i).1),?_⟩⟩
  apply mul_left_cancel₀ p
  dsimp only [Pi.add_apply] at r ⊢
  rw [(r i).2,mul_one,exp_add,← mul_assoc (g i*ξ),mul_assoc (g i) ξ,← c]
  field_simp

end TiltDisk
end YMCS.SignedCover
end
