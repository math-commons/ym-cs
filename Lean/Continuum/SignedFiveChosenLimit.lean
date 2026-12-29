import SignedFiveChosenWords
import CloverShellCascadeCriterion
/-! Recover the original target from retained and intrinsically centered measurements on aligned meshes. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

def SelectedFirst (o : ℕ+) (θ : ℝ) (k : ℤ) (R P : Selection) :=
  ∀ L ∈ sizes, ∃ z : ℝ,
    Tendsto (fun q => (chosenFirst k R P q:ℂ)) (aligned o θ L) (𝓝 (z:ℂ))

def SelectedProducts (o : ℕ+) (θ : ℝ) (k : ℤ) (R : Selection) :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Fin n → Label, ∀ X ∈ separated n, ∃ z : ℂ,
    Tendsto (chosenWord k R A) (strideNode (blockPower o.val θ) univ X) (𝓝 z)

theorem chosen_limit (k : ℤ) (p : Reliable k.natAbs R) (s : Reliable k.natAbs P)
    (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔ SelectedFirst o θ k.natAbs R P ∧ SelectedProducts o θ k.natAbs R := by
  rw [reduced_abs k hg hr,recover_first m a.le b,
    stride_all k.natAbs (w:=blockPower o.val θ) (radix_scale m a.le b)]
  apply and_congr
  · unfold AlignedFirst SelectedFirst
    refine forall_congr' fun L => forall_congr' fun e => exists_congr fun z => ?_
    exact (agree_limit ((p.first_zero s e).mono_left (show aligned o θ L ≤
      approach thermalNode L from inf_le_left))).symm
  unfold OnStride SelectedProducts
  refine forall_congr' fun n => forall_congr' fun w => forall_congr' fun A =>
    forall_congr' fun X => forall_congr' fun e => exists_congr fun z => ?_
  exact (agree_limit ((p.word_zero (X:=X) e.1 (by omega) A).mono_left
    (stride_le (blockPower o.val θ) univ X))).symm

end YMCS.Marked.Shell.LocalPhase
end
