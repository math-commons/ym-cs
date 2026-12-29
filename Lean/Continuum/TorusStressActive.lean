import TorusStressScore
/-! One whole aligned block on the physical box and one layer on the reference cube. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow

def active (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) :=
  score k (activeRoute o p o.val θ) (activeRoute 1 p o.val θ)
    (radixStep o.val θ) (fun _ => 1)

lemma active_reliable (k : ℤ) (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (m : ℕ+) :
    Reliable k (activeRoute m p o.val θ) :=
  reliable_route m p (measured_grows m p (grid_unlimited u a)) k

theorem active_limit (f : Replicas.Profile k P) (h : Regular P) (p : 0 < τ)
    (u : 1 < o.val) (a : 0 < θ) (b : θ < 1) (e : L ∈ sizes) :
    Tendsto (active k o p θ) (approach thermalNode L) (𝓝 (stress P L 1)) :=
  score_limit f h (active_reliable k p u a o) (active_reliable k p u a 1) e
    ⟨(radix_small u a.le b L).2,.of_forall (radix_pos u θ)⟩
    ⟨(fixed_jump L 1).2,.of_forall fun _ => one_pos⟩

theorem active_sheet (k : ℤ) (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (e : L ∈ sizes) :
    Tendsto (fun q => active k o p θ q - sheetRead k q) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨P,h,f⟩ := actual k
  simpa only [sub_self] using (active_limit f h p u a b e).sub (sheet_limit f h e)

end YMCS.Marked.Stress
end
