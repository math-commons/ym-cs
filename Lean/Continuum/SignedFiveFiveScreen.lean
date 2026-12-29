import SignedFiveFiveGrowth
/-! A closed test with arbitrarily small slack on a common subsequence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

def passesFive (F : ℕ → Five.Box) (u v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ d in atTop, Five.delta (F d) ≤ u+ε ∧ Real.exp (Five.logB (F d)) ≤ v+ε

theorem passes_iff (a : Reliable k R) (h : 0 < s) (p : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 ≤ θ) (b₀ : θ < 1) (u v : ℝ) :
    passesFive (sequenceBox k R o θ s) u v ↔
      Five.delta (Five.box P s) ≤ u ∧ Real.exp (Five.logB (Five.box P s)) ≤ v := by
  obtain ⟨c,d⟩ := sequence_limits a h p w t₀ b₀
  constructor
  · intro e
    constructor
    · apply le_of_forall_pos_le_add
      intro ε pε
      exact le_of_tendsto_of_frequently c ((e ε pε).mono fun _ t => t.1)
    apply le_of_forall_pos_le_add
    intro ε pε
    exact le_of_tendsto_of_frequently d ((e ε pε).mono fun _ t => t.2)
  rintro ⟨l,r⟩ ε pε
  apply Eventually.frequently
  filter_upwards [c.eventually (gt_mem_nhds (l.trans_lt (lt_add_of_pos_right _ pε))),
    d.eventually (gt_mem_nhds (r.trans_lt (lt_add_of_pos_right _ pε)))] with j f g
  exact ⟨le_of_lt f,le_of_lt g⟩

end YMCS.Marked.Shell.LocalPhase
end
