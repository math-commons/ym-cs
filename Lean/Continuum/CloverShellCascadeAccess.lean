import CloverShellCascadeSeams
/-! Supply a first window directly for fine boxes meeting the side floor. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

open Slice.Continuation.Combined.Axial.RegularCover

def Access (l : ℕ+) (τ : ℝ) (k : ℤ) (K r ε c δ B : ℝ) :=
  ∀ {M : Shape}, SideFloor δ (l.val*B) (fine l M) →
    ∃ D : Window l M, Includes D B ∧ Located D τ B ε k c K r

theorem spatial_access {g : 0 < ρ} {u : Sequence l τ g.le m t}
    (e : SpatialGrid (g := g) u k K r ε c δ B) :
    Access l τ k K r ε c δ B := by
  intro M h
  obtain ⟨i,_,a⟩ := exists_min_image univ (fun j => (M j).val) univ_nonempty
  have y : δ*B ≤ ((M i).val:ℝ) := by
    have d := h i
    change δ*(l.val*B) ≤ (↑(l.val * (M i).val):ℝ) at d
    rw [Nat.cast_mul,mul_left_comm] at d
    exact le_of_mul_le_mul_left d (by positivity)
  obtain ⟨⟨v,w,b⟩,f⟩ := e (M := M) (M i).property (fun j => a j (mem_univ j)) y
  obtain ⟨⟨D,s⟩,q⟩ := f b
  exact ⟨D,q D s⟩

theorem access_supply (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/10 →
      ∃ c, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℝ in atTop, Access l τ k K r ε c δ B := by
  obtain ⟨ρ,m,t,g,u,K,r,w,f,q⟩ := stationary_mixing hl ht
  refine ⟨K,r,w,f,fun k ε a b => ?_⟩
  obtain ⟨_,c,h,_,j⟩ := q k ε a b
  exact ⟨c,h,fun δ d => (j δ d).mono (fun _ p => spatial_access (g := g) p)⟩

end
end YMCS.Torus.Vacuum.Comparison
