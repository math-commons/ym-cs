import CloverShellSmoothFloor
/-! Mesh-independent bounds in physical lengths for every longitudinal difference of the signed clover mean. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

lemma step_scale (q : Mesh 1) (p : 0 < δ) (j : ℕ) :
    (j:ℝ)/((2*blocks δ q:ℕ):ℝ) ≤ (q.a*j)/δ := by
  have c := blocks_pos δ q
  have b : δ ≤ q.a * (blocks δ q:ℝ) := by
    rw [mul_comm,← div_le_iff₀ q.pos,blocks,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_div_iff₀ (by positivity) p]
  refine (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) j)).trans ?_
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : blocks δ q ≤ 2*blocks δ q))
    (mul_nonneg q.pos.le (by positivity))

theorem arm_high (l h : ℕ) (t : Reaches L jump D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ p : Label,
      ‖variation (jump q) (meanAt (beta 1 q.a) l (A.len q) (E.len q) p) h (S.len q)‖ ≤
        C*(q.a*jump q)^h := by
  obtain ⟨ρ,g,y⟩ := room (rect_pos S A E)
  let δ := ρ/((h:ℝ)+5)
  have u : 0 < δ := by unfold δ; positivity
  have z : δ*((h:ℝ)+5) = ρ := div_mul_cancel₀ _ (by positivity)
  have r : 16*δ ≤ 4*ρ := by nlinarith [mul_nonneg u.le (Nat.cast_nonneg (α:=ℝ) h)]
  have a : 16*δ < A.size := r.trans_lt (y 0)
  have b : 16*δ < E.size := r.trans_lt (y 1)
  have c : 2*δ*((h:ℝ)+5) < S.size := by
    rw [mul_assoc,z]; exact lt_trans (by linarith : 2*ρ < 4*ρ) (y 2)
  obtain ⟨B,v⟩ := strip_moving A E (l:ℤ) u a b
  obtain ⟨D,w,m⟩ := floor_window S A E (l:ℤ) u t h
  have K := quotient_positive (amplitude_pos B) w 2 h
  refine ⟨quotientCost (amplitude B) 2 D h/δ^h,by positivity,?_⟩
  filter_upwards [v,m,long_arm S u h c,shorter_arm A u a,shorter_arm E u b] with q j d e v₁ v₂ p
  have t₀ := blocks_pos δ q
  unfold span at v₁ v₂
  have t₁ := normal_mean (beta_pos q).le t₀ j e (by omega) (by omega) p w d
  refine t₁.high.trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (step_scale q u _) h) K.le

end Unpaired

end YMCS.Marked.Shell
end
