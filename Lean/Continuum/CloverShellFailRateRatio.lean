import CloverShellFailRateScalar
/-! Uniform comparison of the two scalar factors multiplying the old rejection cost, independent of both depths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}

theorem Proportional.ratio (a : Proportional p J Z₁ C) (d : Proportional p I Z₂ C)
    (v : Relative p J I ε) (u : J.a 1 ≠ 0) (w : I.a 1 ≠ 0)
    (z : Z₁ ≠ 0) (y : Z₂ ≠ 0) (e : 0 ≤ ε) (b : ε * C ≤ 1/4) :
    ‖I.a 1 / Z₂‖ / ‖J.a 1‖ ≤ 8 / ‖Z₁‖ := by
  have t := a.transfer v u e b
  rw [reduced_formula,norm_div,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr w)] at t
  have h := t.trans (mul_le_mul_of_nonneg_right d.upper (norm_nonneg _))
  rw [norm_div,div_div,div_le_div_iff₀
    (mul_pos (norm_pos_iff.mpr y) (norm_pos_iff.mpr u)) (norm_pos_iff.mpr z)]
  linarith only [h]

lemma mesh_proportional (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (h : Proportional p J (Z N β k) C) :
    Proportional p J (Z q.sides (beta 1 q.a) k) C := by
  subst N β
  exact h

lemma factor_room (l : ℕ+) (ρ B ε : ℝ) (g : 0 < ρ) (e : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ ∀ F ≤ B, t * terminalFactor l ρ F ≤ 1/4 := by
  have u := Real.exp_pos (Forest.rejectionRate l ρ/16*B)
  have v : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  refine ⟨min ε (1/4/terminalFactor l ρ B),lt_min e (div_pos (by norm_num) u),
    min_le_left _ _,fun F f => ?_⟩
  refine (mul_le_mul (min_le_right _ _) ?_ (Real.exp_pos _).le
     (div_pos (by norm_num) u).le).trans_eq (div_mul_cancel₀ _ u.ne')
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left f (by positivity))

end MarkFlow

end YMCS.Marked.Shell
end
