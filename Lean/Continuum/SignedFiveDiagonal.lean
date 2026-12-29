import SignedFiveSelector
import SignedFiveTrim
/-! A single growing order works on the full fixed-period filter for all fixed words and rates. -/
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

def Stage (l : ℕ+) (τ : ℝ) (k : ℤ) (r : ℕ) (q : Mesh 1) :=
  ∀ n j : Fin (r+1), Tiny l τ k n.val j.val r q

lemma stage_ready (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (r : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Stage l τ k r q :=
  eventually_all.mpr fun n => eventually_all.mpr fun j => trim k h l p n.val j.val r

theorem advancing (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ)
    {budget : Mesh 1 → ℕ} (w : Tendsto budget (approach thermalNode L) atTop) :
    ∃ v : Mesh 1 → ℕ, Tendsto v (approach thermalNode L) atTop ∧
      (∀ q, v q ≤ budget q) ∧
      ∀ n j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L, Tiny l τ k n j (v q) q := by
  obtain ⟨v,t,u,e⟩ := growing_degree w (stage_ready k h l p)
  refine ⟨v,t,u,fun n j => ?_⟩
  filter_upwards [e,t.eventually (eventually_ge_atTop n),t.eventually (eventually_ge_atTop j)]
    with q b x y
  exact b ⟨n,Nat.lt_succ_of_le x⟩ ⟨j,Nat.lt_succ_of_le y⟩

end YMCS.Marked.Shell.LocalPhase
end
