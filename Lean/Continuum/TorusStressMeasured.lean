import TorusStressInside
/-! An unconditional shrinking-window measurement of the signed Wilson response and selections on both sides. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def chosen (k : ℤ) (q : Mesh 1) := band (balance q k) (sheetRead k q) q.ref.val

lemma cap_large (L : Period) :
    Tendsto (fun q : Mesh 1 => q.ref.val) (approach thermalNode L) atTop :=
  tendsto_natCast_atTop_iff.mp (ref_infty L)

theorem chosen_agrees (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    Agrees (approach thermalNode L) (fun q => balance q k) (chosen k) (stress P L 1) :=
  (wilson_mean f h e).optimal (sheet_limit f h e) (cap_large L)

theorem nearby (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    Sides (approach thermalNode L) (fun q => drive q k) (chosen k) (stress P L 1) :=
  (chosen_agrees f h e).inside (wilson_primitive k)

def leftDrive (k : ℤ) (q : Mesh 1) :=
  (∫ s in (1-chosen k q)..1, drive q k s) / chosen k q

def rightDrive (k : ℤ) (q : Mesh 1) :=
  (∫ s in (1:ℝ)..(1+chosen k q), drive q k s) / chosen k q

theorem measured_drive (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    Tendsto (chosen k) (approach thermalNode L) (𝓝 0) ∧
    Tendsto (leftDrive k) (approach thermalNode L) (𝓝 (stress P L 1)) ∧
    Tendsto (rightDrive k) (approach thermalNode L) (𝓝 (stress P L 1)) := by
  have w := chosen_agrees f h e
  refine ⟨w.2.1,w.2.2.1.congr fun q => ?_,w.2.2.2.congr fun q => ?_⟩
  · rw [chord,leftDrive,Stencil.interval q k (sub_pos.mpr (w.1 q).2) one_pos,
      show (1:ℝ) - chosen k q - 1 = -(chosen k q) by ring,div_neg,← neg_div,neg_sub]
  rw [chord,rightDrive,Stencil.interval q k one_pos (add_pos one_pos (w.1 q).1),
    add_sub_cancel_left]

end YMCS.Marked.Stress
end
