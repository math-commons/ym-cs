import SignedFiveCombineClean
/-! Conditional on W the kernel's low-noise requirement is a single condition on W. -/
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

lemma noise_iff (U : Field (Cells.fine o M)) (W : Field M) (t : ℝ) :
    LowNoise U (W * Vacuum.predict o M U) t ↔ quiet W t := by
  simp only [LowNoise,quiet,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_right]

lemma all_pass (b : 0 ≤ t) (V : Field M) :
    (pass (outerTests M t) univ).w V = if flat t V then 1 else 0 := by
  simpa only [outerTests,gate,hit,prod_empty,one_mul] using at_all_faces V b

lemma core_fact (U : Field (Cells.fine o M)) (W : Field M) (B : ℝ) (b : 0 ≤ MarkFlow.radius B) :
    (coreCut o M B).accept U (W * Vacuum.predict o M U) =
    if quiet W (MarkFlow.radius B) then
      (if flat (MarkFlow.radius B) U then 1 else 0) *
        (pass (outerTests M (MarkFlow.radius B)) univ).w (W * Vacuum.predict o M U)
    else 0 := by
  rw [all_pass b]
  let V := W * Vacuum.predict o M U
  have e := Forest.core_iff B U V
  unfold V at e
  rw [noise_iff] at e
  by_cases h : (coreCut o M B).accept U (W * Vacuum.predict o M U) ≠ 0
  · obtain ⟨i,j,k⟩ := e.mp h
    rw [if_pos k,if_pos i,if_pos j,one_mul]
    exact Forest.core_indicator B U V h
  have a := mt e.mpr h
  rw [not_ne_iff.mp h]
  split_ifs <;> norm_num
  tauto

end YMCS.Marked.Shell.LocalPhase
end
