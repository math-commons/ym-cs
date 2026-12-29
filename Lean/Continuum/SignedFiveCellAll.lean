import SignedFiveCellTend
/-! Uniform eventual statements over the whole nearest-reference interval. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

lemma all_cell {H : ∀ i, ∀ b, b ∈ betaCell (Q i) → Prop}
    (a : ∀ (v : ι → ℝ) (e : ∀ i, v i ∈ betaCell (Q i)), ∀ᶠ i in G₁, H i (v i) (e i)) :
    ∀ᶠ i in G₁, ∀ b, ∀ e : b ∈ betaCell (Q i), H i b e := by
  have y (i : ι) : ∃ b, ∃ e : b ∈ betaCell (Q i), H i b e → ∀ u, ∀ t : u ∈ betaCell (Q i), H i u t := by
    by_cases g : ∀ u, ∀ t : u ∈ betaCell (Q i), H i u t
    · exact ⟨_,cell_in _,fun _ => g⟩
    push Not at g
    obtain ⟨u,t,v⟩ := g
    exact ⟨u,t,fun h => (v h).elim⟩
  choose v e f₀ using y
  exact (a v e).mono fun i j => f₀ i j

lemma all_mesh {P : Mesh 1 → Prop} (e : ∀ᶠ q in approach thermalNode L, P q) :
    ∀ᶠ q in approach thermalNode L, ∀ b, ∀ h : b ∈ betaCell q, P (regrid q b h) :=
  all_cell (Q:=id) fun _ h => (respace (L:=L) tendsto_id h).eventually e

set_option maxHeartbeats 800000 in
lemma all_obs {P : Observation 1 n → Prop} (e : ∀ᶠ o in approach fieldNode X, P o) :
    ∀ᶠ o in approach fieldNode X, ∀ b, ∀ h : b ∈ betaCell o.grid, P (replaceGrid o b h) :=
  by
  refine all_cell (ι:=Observation 1 n) (Q:=fun o : Observation 1 n => o.grid) (G₁:=approach fieldNode X)
    (H:=fun o b h => P (replaceGrid o b h)) ?_
  intro v h
  have z : Tendsto (fun o => replaceGrid o (v o) (h o))
      (approach fieldNode X) (approach fieldNode X) :=
    resample (X:=X) (O:=fun o => o) (u₁:=v) tendsto_id h
  exact z.eventually e

end YMCS.Marked.Shell.LocalPhase
end
