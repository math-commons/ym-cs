import TorusStressAdjacent
/-! The selected widths and their one-sided covariance test can use either the exact geometric readings or retained histories. -/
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

variable {τ θ : ℝ} {o : ℕ+}

theorem sheet_sharp (k : ℤ) (e : L ∈ sizes) :
    Tendsto (fun q => drive q k 1 - sheetRead k q) (approach thermalNode L) (𝓝 0) ↔
    Sharp (approach thermalNode L) (fun q => bend q k) (chosen k) := by
  obtain ⟨P,h,f⟩ := actual k
  exact (same_reading (sheet_limit f h e)).symm.trans
    ((chosen_agrees f h e).sharp (wilson_primitive k) (wilson_deriv k)
      (fun q _ => bend_cont q k))

def chosenActive (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (q : Mesh 1) :=
  band (balance q k) (active k o p θ q) q.ref.val

theorem near_active (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes)
    (p : 0 < τ) (u : 1 < o.val) (r : 0 < θ) (s : θ < 1) :
    Agrees (approach thermalNode L) (fun q => balance q k) (chosenActive k o p θ)
      (stress P L 1) :=
  (wilson_mean f h e).optimal (active_limit f h p u r s e) (cap_large L)

theorem active_sharp (k : ℤ) (e : L ∈ sizes) (p : 0 < τ)
    (u : 1 < o.val) (r : 0 < θ) (s : θ < 1) :
    Tendsto (fun q => drive q k 1 - active k o p θ q) (approach thermalNode L) (𝓝 0) ↔
    Sharp (approach thermalNode L) (fun q => bend q k) (chosenActive k o p θ) := by
  obtain ⟨P,h,f⟩ := actual k
  exact (same_reading (active_limit f h p u r s e)).symm.trans
    ((near_active f h e p u r s).sharp (wilson_primitive k) (wilson_deriv k)
      (fun q _ => bend_cont q k))

end YMCS.Marked.Stress
end
