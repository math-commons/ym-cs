import SignedFiveCellAll
/-! The signed bounds needed for all derivatives hold everywhere in each moving cell. -/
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

lemma LocalWord.pad (a : LocalWord n F) (b : n ≤ m) : LocalWord m F := by
  induction b with
  | refl => exact a
  | step _ ih => simpa only [one_mul] using ih.insert 0 (unit_box _)

lemma census_from (p : Products β k N (d+1) B) :
    ∀ n ≤ d, ∀ F : Field N → ℂ, LocalWord n F → ‖Torus.expectation β k F‖ ≤ baseBound (d+1) B := by
  intro n a F h₀
  obtain ⟨x,A,g,rfl⟩ := h₀.pad (a.trans (Nat.le_succ d))
  exact p.raw x g

theorem cell_census (k : ℤ) (h₀ : L ∈ sizes) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in approach thermalNode L, Census q.sides k (betaCell q) d B := by
  obtain ⟨B,p,g⟩ := all_products k h₀ (Nat.succ_pos d)
  refine ⟨baseBound (d+1) B,zero_le_one.trans (base_ge _ p.le),?_⟩
  filter_upwards [all_mesh g] with q z b e
  have u := z b e
  rw [re_beta] at u
  exact census_from u

end YMCS.Marked.Shell.LocalPhase
end
