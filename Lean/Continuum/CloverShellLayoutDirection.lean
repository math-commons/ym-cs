import CloverShellLayoutSlope
/-! One-sided variation of the complete signed clover mean at common spacing. -/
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

theorem lengthen (k : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, S.len q ≤ T.len q →
      ∀ p, ‖armMean S A E k p q - armMean T A E k p q‖ ≤ K*armDistance S T q := by
  obtain ⟨ρ,g,t⟩ := room (rect_pos S A E)
  let δ := ρ/4
  have u : 0 < δ := by unfold δ; positivity
  have x : 16*δ < S.size := by
    have y : 4*ρ < S.size := t 2
    unfold δ; linarith
  have a : 16*δ < A.size := by
    have y : 4*ρ < A.size := t 0
    unfold δ; linarith
  have b : 16*δ < E.size := by
    have y : 4*ρ < E.size := t 1
    unfold δ; linarith
  obtain ⟨B,l⟩ := strip_moving A E k u a b
  obtain ⟨C,c⟩ := ramp_moving S A E k
  obtain ⟨D,_,y⟩ := bound_arm (commonArm 0 L u) T A E k
  have z := add_pos (amplitude_pos B) (amplitude_pos C)
  refine ⟨Real.exp D*(amplitude B+amplitude C)/δ,by positivity,?_⟩
  filter_upwards [l,c,y,shorter_arm S u x,
    (rect_limit S A E (spacing L)).eventually (wide_eventually (rect_pos S A E)),
    (rect_limit T A E (spacing L)).eventually (wide_eventually (rect_pos T A E))]
      with q f h g j r w m p
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le m
  rw [zero_arm,e] at g
  have h₀ := blocks_pos δ q
  unfold span at j
  have v := partial_change (d:=d) (beta_pos q) h₀ (by omega : 8+2*(2*blocks δ q) ≤ S.len q)
    f h ((neg_le_abs _).trans g) p ⌈beta 1 q.a⌉₊
  rw [armDist_eq S T e]
  change Wide (dim (S.len q) (A.len q) (E.len q)) at r
  change Wide (dim (T.len q) (A.len q) (E.len q)) at w
  unfold armMean
  rw [exact_mean r (beta_pos q).le,exact_mean w (beta_pos q).le]
  change ‖partialMean _ _ (dim (S.len q) (A.len q) (E.len q)) _ _ -
    partialMean _ _ (dim (T.len q) (A.len q) (E.len q)) _ _‖ ≤ _
  rw [e]
  exact slope_cost q u (norm_nonneg _) (v.trans_eq (by ring))

end Unpaired

end YMCS.Marked.Shell
end
