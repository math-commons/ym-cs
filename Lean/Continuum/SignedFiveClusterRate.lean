import SignedFiveCellFamily
/-! Every distinct selected cell contributes its full energy threshold. -/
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

lemma CellFamily.pack (v : CellFamily N r i t x u₀) (S : Finset ι) (b : S.Nonempty) :
    laid (radius r) 1 N (cellTest r i) (cluster (radius r) x u₀ S) S.card (S.card*t) := by
  let a : Fin S.card ≃ S := (Finset.equivFin S).symm
  rw [numbered S a]
  have h : Function.Injective (fun j => x (a j)) := v.inj.comp
    (Subtype.val_injective.comp a.injective)
  have y := grid_placement N (z:=fun _ => t) (P:=cellTest r i) (i:=1)
    (u:=fun j => u₀ (a j)) h (card_pos.mpr b)
    (fun j d => v.fit (a j) d) (fun j d => v.box (a j) d) (fun j => v.rare (a j))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using y

theorem LinearGrid.cluster_bound (p : LinearGrid β k r i N B) (v : CellFamily N r i t x u₀)
    (S : Finset ι) (b : S.Nonempty) (w : S.card ≤ i) :
    readout β k N (cluster (radius r) x u₀ S) ≤ exp (B-β*t/16)^S.card := by
  refine (p _ w _ _ (v.pack S b)).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  ring

end YMCS.Marked.Shell.LocalPhase
end
