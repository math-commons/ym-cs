import CloverShellBlockGridBoth
/-! The same paired selection and error bounds work simultaneously for both physical tests on the two input grids. -/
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

lemma fit_mesh (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (h : ∃ A : Channel N M, Active p A β J) :
    ∃ C : Channel q.sides M, Active p C (beta 1 q.a) J := by
  subst N β
  exact h

theorem signed_selection (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ r : Torus.ObservationGrid.Recipe l τ k, ∀ a : ℝ, 0 < a →
        ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B : ℝ, ∀ M : Shape,
        ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
          ∀ F, B₁ ≤ F → F ≤ B → WindowSize a r.V F M → ∀ n m : ℕ, d ≤ n → d ≤ m →
            ∀ q s : Mesh 1, q.sides = inputGrid l n M → s.sides = inputGrid l m M →
            beta 1 q.a = F*l.val^n → beta 1 s.a = F*l.val^m →
            ∃ (J I : Laws M) (C : Channel q.sides M) (D₂ : Channel s.sides M),
              ReadAt r.setup r.γ r.D M F n J ∧ ReadAt r.setup r.γ r.D M F m I ∧
              Active r.setup C (beta 1 q.a) J ∧ Active r.setup D₂ (beta 1 s.a) I ∧
              Relative r.setup J I ε ∧ Both r.setup q s C D₂ J I ε := by
  obtain ⟨L,u⟩ := active_cap ht
  refine ⟨L,fun l o h y k => ?_⟩
  obtain ⟨r,_,t⟩ := u l o h y k
  refine ⟨r,fun a z => ?_⟩
  obtain ⟨B₁,_,x,v⟩ := t a z
  refine ⟨B₁,x,fun B M ε e => ?_⟩
  obtain ⟨d,w⟩ := v B M ε e
  refine ⟨d,fun F f g j n m i b q s Q S V W => ?_⟩
  obtain ⟨J,I,h₁,h₂,r₁,r₂,c⟩ := w F f g j n m i b
  obtain ⟨C,c₁⟩ := fit_mesh q Q V r₁
  obtain ⟨D₂,c₂⟩ := fit_mesh s S W r₂
  exact ⟨J,I,C,D₂,h₁,h₂,c₁,c₂,c,both_estimates c₁ c₂ c⟩
end MarkFlow

end YMCS.Marked.Shell
end
