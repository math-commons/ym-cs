import SignedFiveAnchorTests
/-! An exact reference grid and a cancellation test for the signed energy response. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

theorem anchor_criterion (k : ℤ) (g₀ : CellNet δ P) (u₀ : 0 < δ) (m₀ : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < φ) (b₀ : φ < 1) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) :
    FixedTorusLimit g k R ↔ (NetFirst ExactCount o θ k.natAbs ∧ NetWords ExactCount o θ k.natAbs)
      ∧ ThermalTests P o φ k.natAbs := by
  constructor
  · intro h₀
    obtain ⟨l,y⟩ := (reduced_abs k hg hr).mp h₀
    exact anchor_necessary P o θ φ l y
  rintro ⟨⟨l,y⟩,e⟩
  exact (net_criterion k g₀ u₀ m₀ (a.trans v.le) b₀ hg hr).mpr (anchor_sufficient a v l y e)

lemma choose_equiv (o : ℕ+) (θ : ℝ) (P : Mesh 1 → Prop) (k : ℤ) {R R₁ : Selection}
    (p : Reliable k R) (s₀ : Reliable k R₁) :
    (NetFirst P o θ k ∧ NetWords P o θ k) ↔ NetChosenFirst P o θ k R R₁ ∧ NetChosenWords P o θ k R := by
  apply and_congr
  · unfold NetFirst NetChosenFirst
    refine forall_congr' fun L => forall_congr' fun e => exists_congr fun z => ?_
    have t : aligned o θ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
    exact (agree_limit ((p.first_zero s₀ e).mono_left
      ((net_le P _ id).trans t))).symm
  unfold NetWords NetChosenWords
  refine forall_congr' fun n => forall_congr' fun w => forall_congr' fun A =>
    forall_congr' fun X => forall_congr' fun e => exists_congr fun z => ?_
  exact (agree_limit ((p.word_zero (X:=X) e.1 (by omega) A).mono_left
    ((net_le P _ Observation.grid).trans (stride_le (blockPower o.val θ) univ X)))).symm

theorem exact_measured (k : ℤ) (u₀ : 0 < δ) (p : 0 < τ) (m₀ : 1 < o.val)
    (a : 0 < θ) (v : θ < φ) (b₀ : φ < 1) {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      (NetChosenFirst ExactCount o θ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ) ∧
       NetChosenWords ExactCount o θ k.natAbs (activeRoute o p o.val θ)) ∧
      ThermalTests (IsMidpoint δ) o φ k.natAbs := by
  rw [anchor_criterion k (midpoint_net δ) u₀ m₀ a.le v b₀ hg hr]
  exact and_congr (choose_equiv o θ ExactCount k.natAbs
    (reliable_route o p (measured_grows o p (grid_unlimited m₀ a)) _)
    (reliable_route 1 p (measured_grows 1 p (grid_unlimited m₀ a)) _)) Iff.rfl

end YMCS.Marked.Shell.LocalPhase
end
