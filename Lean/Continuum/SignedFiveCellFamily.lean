import SignedFiveLinearGrid
import CloverShellLayoutBox
/-! Families indexed by arbitrary finite sets, with fixed cell width and distinct addresses. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

def slotted (r : ℕ) (a : Index) (u : Probe) :=
  walk 1 ((r+1)*a 1) (walk 0 ((r+1)*a 0) (walk 2 ((r+1)*a 2) u))

def cluster (r : ℕ) (x : ι → Index) (u : ι → Probe) (S : Finset ι) : Probe where
  f U := ∏ j ∈ S, (slotted r (x j) (u j)).f U
  meas := by
    exact Finset.measurable_prod _ fun _ _ => (slotted _ _ _).meas
  pos U := prod_nonneg fun _ _ => (slotted _ _ _).pos U
  hi U := prod_le_one (fun _ _ => (slotted _ _ _).pos U) (fun _ _ => (slotted _ _ _).hi U)

lemma numbered (S : Finset ι) (a : Fin S.card ≃ S) (r : ℕ) (x : ι → Index) (u : ι → Probe) :
    cluster r x u S = together univ (distribute r (fun j => x (a j)) (fun j => u (a j))) := by
  apply equal_mask
  intro U
  let v := fun j => (slotted r (x j) (u j)).f U
  change (∏ j ∈ S, v j) = ∏ j, v (a j)
  rw [← prod_attach S v]
  exact (Equiv.prod_comp a (fun j => v j)).symm

structure CellFamily (N : Shape) (r i : ℕ) (t : ℝ) (x : ι → Index) (u : ι → Probe) : Prop where
  inj : Function.Injective x
  fit : ∀ j d, (radius r+1)*(x j d+1)+2 < (N d).val
  box : ∀ j d, block (radius r) d (u j)
  rare : ∀ j, cellTest r i (u j) 1 t

end YMCS.Marked.Shell.LocalPhase
end
