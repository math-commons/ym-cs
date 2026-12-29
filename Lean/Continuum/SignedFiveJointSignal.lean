import SignedFiveHeld
/-! Uniform conditional comparison for the simultaneous fine, coarse and noise conditions. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Torus.Vacuum.Slice
variable {B : ℝ}

lemma noise_le (q : Mesh 1) (o : ℕ+) : noiseLevel o q ≤ cutLevel o q :=
  mul_le_of_le_one_left (MarkFlow.radius_nn (div_pos (beta_pos q) (by positivity)))
    (fraction_small _)

lemma Sound.joint_signal (r₀ : Sound k q o j M) (W : Field M) (i : Site (Cells.fine o M)) :
    PatchSignal (patchWidth o) (spanFine o) (noiseLevel o q / divisor (spanFine o))
      (jointAlarm o (cutLevel o q) (noiseLevel o q) W i) := by
  have a : 0 < spanFine o := Nat.succ_pos _
  have b : 1 ≤ divisor (spanFine o) := le_add_of_nonneg_right (by positivity)
  have u : 0 ≤ noiseLevel o q := (mul_pos (portion_pos o) r₀.pos).le
  exact blend_signal _ (spread_signal (seat_inj _ _)
    (observed_signal r₀.fits (outer_facial _ _) (outer_forces _ _) r₀.pos W)) a
      (by omega) ((div_le_self u b).trans (noise_le q o)) i

lemma Sound.as_joint (r₀ : Sound k q o j M) (W : Field M)
    (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe) :
    heldRead (beta 1 q.a) k (coreCut o M (cooling o q)) (inserted E u) W =
      response q k id (spoiled o W (noiseLevel o q)) univ
        (jointAlarm o (cutLevel o q) (noiseLevel o q) W)
        (guardedTests o (cutLevel o q) W) E u := by
  rw [heldRead,response]
  congr 1
  funext U
  rw [held,guard_exact _ _ _ r₀.pos.le (noise_le q o)]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
