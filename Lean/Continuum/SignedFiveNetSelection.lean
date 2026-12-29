import SignedFiveNetCriterion
/-! Use the smaller set of spacings with any pair of reliable signed reductions. -/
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

def NetChosenFirst (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R R₁ : Selection) :=
  ∀ L ∈ sizes, ∃ z : ℝ,
    Tendsto (fun q => (chosenFirst k R R₁ q:ℂ)) (netFilter P (aligned o θ L) id) (𝓝 (z:ℂ))

def NetChosenWords (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R : Selection) :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Fin n → Label, ∀ X ∈ separated n, ∃ z : ℂ,
    Tendsto (chosenWord k R A)
      (netFilter P (strideNode (blockPower o.val θ) univ X) Observation.grid) (𝓝 z)

theorem net_selection (k : ℤ) (g₀ : CellNet δ P) (p₀ : 0 < δ) {R R₁ : Selection} (p : Reliable k.natAbs R)
    (s₀ : Reliable k.natAbs R₁) (m₀ : 1 < o.val) (a : 0 ≤ θ) (b₀ : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔ NetChosenFirst P o θ k.natAbs R R₁ ∧ NetChosenWords P o θ k.natAbs R := by
  rw [net_criterion k g₀ p₀ m₀ a b₀ hg hr]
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

end YMCS.Marked.Shell.LocalPhase
end
