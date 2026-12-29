import CloverShellCoarseBoxRead
/-! All-order physical estimates for clovers in an arbitrary configuration leaving free intervals at the seams. -/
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

def BoxRoom (q : Mesh 1) (v w : Fin n → Index) :=
  8+T.len q ≤ S.len q ∧ FitsBox (T.len q) (A.len q) (E.len q) (S.len q - T.len q) v w

lemma FitsBox.lower {v w : Fin n → Index} (a : FitsBox j m b s v w) (c : i ≤ j) :
    FitsBox i m b s v w :=
  ⟨a.1,fun t => by have := a.2.1 t; omega,fun t => by have := a.2.2.1 t; omega,a.2.2.2⟩

theorem boxes_high (l h : ℕ) (n₀ : 0 < n) (t : Reaches L jump D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (x y : Fin n → Index), BoxRoom S T A E q x y → ∀ p : Fin n → Label,
        ‖variation (jump q) (boxProducts l q (A.len q) (E.len q) x y p) h (S.len q)‖ ≤
          C*(q.a*jump q)^h/q.a^(3*n) := by
  obtain ⟨ρ,g,y⟩ := room (rect_pos T A E)
  let δ := ρ/((h:ℝ)+5)
  have u : 0 < δ := by unfold δ; positivity
  have z : δ*((h:ℝ)+5) = ρ := div_mul_cancel₀ _ (by positivity)
  have r : 16*δ ≤ 4*ρ := by nlinarith [mul_nonneg u.le (Nat.cast_nonneg (α:=ℝ) h)]
  have a : 16*δ < A.size := r.trans_lt (y 0)
  have b : 16*δ < E.size := r.trans_lt (y 1)
  have c : 2*δ*((h:ℝ)+5) < T.size := by
    rw [mul_assoc,z]; exact lt_trans (by linarith : 2*ρ < 4*ρ) (y 2)
  obtain ⟨B,v⟩ := strip_moving A E (l:ℤ) u a b
  obtain ⟨D,w,m⟩ := floor_window S A E (l:ℤ) u t h
  obtain ⟨P,_,f⟩ := plane_moving A E l n u
  have K := boxCost_pos n h P B n₀ w
  refine ⟨boxCost n h P B D/δ^h,by positivity,?_⟩
  filter_upwards [f,v,m,long_arm T u h c,shorter_arm A u a,shorter_arm E u b] with q j₀ j d e v₁ v₂
  rintro x y ⟨a₀,a₁⟩ p
  have t₀ := blocks_pos δ q
  unfold span at v₁ v₂
  have t₁ := box_window (beta_pos q) t₀ j₀ n₀
    (r:=S.len q - T.len q) (by omega) (by omega) (by omega) (by omega) (a₁.lower (by omega)) p j w d
  unfold boxProducts
  rw [variation_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  refine div_le_div_of_nonneg_right (t₁.high.trans ?_) (pow_nonneg q.pos.le _)
  rw [div_mul_eq_mul_div,mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (step_scale q u _) h) K.le
end Unpaired

end YMCS.Marked.Shell
end
