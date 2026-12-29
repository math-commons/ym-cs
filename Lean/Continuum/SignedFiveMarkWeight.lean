import SignedFiveAlarmPower
/-! Marked pushforward of the physical density before any global rejection. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def sent (l : ℕ+) (τ : ℝ) (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ)
    (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)) :=
  (Cut.whole l M).applyK (cooling l q/τ)
    (fun U => density (beta 1 q.a) k U * physicalWord q d a z U)

lemma sent_int (p : 0 < τ) (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ)
    (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)) :
    Integrable (sent l τ k q d a z) (prior M) := by
  have c : Continuous (physicalWord q d a z) :=
    (continuous_finsetProd _ fun _ _ => (Y_continuous _ _ _).sub continuous_const).div_const _
  have g : 0 < cooling l q := div_pos (beta_pos q) (by positivity)
  exact (Cut.whole l M).int_apply (div_pos g p).le
    (((density_continuous _ _).mul c).integrable_of_hasCompactSupport (.of_compactSpace _))

def tallyAt (l : ℕ+) (τ : ℝ) (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) (w : Field M → ℝ) :=
  tally (sent l τ k q d a z) w / Z (Cells.fine l M) (beta 1 q.a) k

end YMCS.Marked.Shell.LocalPhase
end
