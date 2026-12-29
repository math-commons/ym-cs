import SignedFiveWithExtras
/-! Pointwise product of two finite families, with one probe at a shared site. -/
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

variable {u₂ : Site N → Probe}

def jointSite (S E : Finset (Site N)) (u v : Site N → Probe) (x : Site N) : Probe where
  f U := (if x ∈ S then (u x).f U else 1) * (if x ∈ E then (v x).f U else 1)
  meas := by
    apply Measurable.mul
    · split <;> first | exact (u x).meas | exact measurable_const
    · split <;> first | exact (v x).meas | exact measurable_const
  pos U := mul_nonneg (by split; exact (u x).pos U; exact zero_le_one)
    (by split; exact (v x).pos U; exact zero_le_one)
  hi U := mul_le_one₀ (by split; exact (u x).hi U; exact le_rfl)
    (by split; exact (v x).pos U; exact zero_le_one)
    (by split; exact (v x).hi U; exact le_rfl)

lemma joint_local (g : ∀ i ∈ S, Signal w t (u₁ i)) (h : ∀ i ∈ E, block (w-1) 2 (u₂ i))
    (i : Site N) : block (w-1) 2 (jointSite S E u₁ u₂ i) := by
  intro U V e
  simp only [jointSite]
  congr 1
  · split
    next a => rw [(g i a).local_time U V e]
    rfl
  split
  next a => rw [h i a U V e]
  rfl

lemma joint_signal (g : ∀ i ∈ S, Signal w t (u₁ i)) (h : ∀ i ∈ E, block (w-1) 2 (u₂ i))
    (i : Site N) (a : i ∈ S) : Signal w t (jointSite S E u₁ u₂ i) := by
  refine ⟨joint_local g h i,fun N U v => (g i a).fire _ _ (fun e => v ?_)⟩
  simp only [jointSite,if_pos a,e,zero_mul]

end YMCS.Marked.Shell.LocalPhase
end
