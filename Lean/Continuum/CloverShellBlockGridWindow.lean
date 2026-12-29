import CloverShellBlockGridActive
/-! Uniform selection of actual channels on every fixed terminal grid in the admissible physical window. -/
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

theorem active_cap (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Torus.ObservationGrid.Recipe l τ k) (B₀ : ℝ), ∀ a : ℝ, 0 < a →
        ∃ B₁ : ℝ, B₀ ≤ B₁ ∧ 0 < B₁ ∧ ∀ B : ℝ, ∀ M : Shape,
        ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
          ∀ F, B₁ ≤ F → F ≤ B → WindowSize a r.V F M → ∀ n m : ℕ, d ≤ n → d ≤ m →
            ∃ J I : Laws M, ReadAt r.setup r.γ r.D M F n J ∧
              ReadAt r.setup r.γ r.D M F m I ∧
              (∃ A : Channel (inputGrid l n M) M, Active r.setup A (F*l.val^n) J) ∧
              (∃ A : Channel (inputGrid l m M) M, Active r.setup A (F*l.val^m) I) ∧
              Relative r.setup J I ε := by
  obtain ⟨L,u⟩ := Descent.signed_depth_cap ht
  refine ⟨L,fun l o a h k => ?_⟩
  obtain ⟨r,_,_,tr,_,B₀,s⟩ := u l o a h k
  obtain ⟨_,_,w⟩ := tr.budget
  refine ⟨r,B₀,fun δ z => ?_⟩
  obtain ⟨_,_,y⟩ := r.charges.2.2.2 δ z
  obtain ⟨B₁,g₁⟩ := eventually_atTop.1 ((y.and (eventually_ge_atTop B₀)).and
    (eventually_gt_atTop (0:ℝ)))
  refine ⟨B₁,(g₁ B₁ le_rfl).1.2,(g₁ B₁ le_rfl).2,fun B M ε e => ?_⟩
  have c := Forest.count_pos M
  have t := lt_min (half_pos e) zero_lt_one
  obtain ⟨d,b⟩ := s B M _ (div_pos t c)
  refine ⟨d,fun F f t₀ size n m x z => ?_⟩
  obtain ⟨⟨valid,f₀⟩,_⟩ := g₁ F f
  have H : SectionOn r.setup M := (valid.2.2 M size).1
  obtain ⟨J,I,j,i,v⟩ := b F f₀ t₀ n m x z
  have g := j.anchored w
  have q := i.anchored w
  refine ⟨J,I,j,i,read_active H j g,read_active H i q,fun U => ?_⟩
  have e₀ := mul_div_cancel₀ (min (ε/2) 1) c.ne'
  refine (relative_of_log H j i g q v (e₀.le.trans (min_le_right _ _)) U).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [e₀]
  linarith [min_le_left (ε/2) (1:ℝ)]
end MarkFlow

end YMCS.Marked.Shell
end
