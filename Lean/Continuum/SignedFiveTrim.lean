import SignedFiveActual
/-! The estimate is uniform in the entire admissible first window. -/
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

open MarkFlow
variable {T : Field (Cells.fine l M) → ℂ} {D : Window l M}

def Tiny (l : ℕ+) (τ : ℝ) (k : ℤ) (n j r : ℕ) (q : Mesh 1) :=
  ∀ M : Shape, q.sides = Cells.fine l M →
    ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)),
      (∀ i, ‖d i‖ ≤ beta 1 q.a) → ∀ (D : Window l M) (b : 0 ≤ cooling l q / τ),
        ‖discarded D τ k q b d a z - stillDue r D τ k q d a z‖ ≤ q.a^(j+1)

theorem trim (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n j r : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Tiny l τ k n j r q := by
  obtain ⟨C,_,e⟩ := signed_exterior k h l p n r
  have a : Tendsto (fun q : Mesh 1 => C * q.a) (approach thermalNode L) (𝓝 0) := by
    simpa only [mul_zero] using (spacing L).const_mul C
  filter_upwards [e (j+1),a.eventually (gt_mem_nhds zero_lt_one)] with q v u M f d a z o D b
  rw [actual_split]
  refine (v M f d a z o).trans ?_
  rw [pow_succ _ (j+1),mul_comm _ q.a,← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos q.pos _).le u.le

end YMCS.Marked.Shell.LocalPhase
end
