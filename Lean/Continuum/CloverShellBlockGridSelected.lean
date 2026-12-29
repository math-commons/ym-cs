import CloverShellBlockGridRates
/-! Simultaneous comparison on actual depth histories with signed layer losses for both target observables. -/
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

theorem signed_layers (ht : 0 < τ) :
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
              Relative r.setup J I ε ∧ LayerBoth r.setup q s C D₂ J I ε := by
  obtain ⟨L,h⟩ := signed_selection ht
  refine ⟨L,fun l o u w k => ?_⟩
  obtain ⟨r,c⟩ := h l o u w k
  refine ⟨r,fun a x => ?_⟩
  obtain ⟨B₁,g,t⟩ := c a x
  refine ⟨B₁,g,fun B M ε e => ?_⟩
  obtain ⟨d,y⟩ := t B M ε e
  refine ⟨d,fun F f b z n m i j q s Q S V W => ?_⟩
  obtain ⟨J,I,C,D₂,j₁,j₂,c₁,c₂,v,_⟩ := y F f b z n m i j q s Q S V W
  exact ⟨J,I,C,D₂,j₁,j₂,c₁,c₂,v,both_layers c₁ c₂ v⟩
end MarkFlow

end YMCS.Marked.Shell
end
