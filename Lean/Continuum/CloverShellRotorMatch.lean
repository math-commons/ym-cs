import CloverShellRotorRoute
/-! Identify the physical stationary integral and the true first conditional means with the normalized high product. -/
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

variable {R : Field (fine l M) → ℝ} {E : Branch l M β τ R}
    {w : Allowance} {V₀ : Field M}

lemma match_at (b : 0 < B) (h : WindowStep w a.next E D (√B)⁻¹ (widthAt ε B))
    (v : V ∈ region M a.next) (k : ℤ) (c D₁ : ℝ)
    (h₀ : ∀ Z : Form (Slice.bare l M τ (normalizedAction β R) V (E.center V)),
        CenteredControl Z k B ε c D₁) :
    let Z := Classical.choice (h.forms V v)
    MatchedWindow Z D B ε k V := by
  let Z := Classical.choice (h.forms V v)
  have e {F : Field (fine l M) → ℂ} (p : Admitted F) :=
    high_value b h p (B₀ := F) (fun _ _ => rfl) V v
  have z := e (Slice.signed (l.val*B) k)
  constructor
  · rw [windowMass,z,high_factor b h v]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (common_pos Z volume (by positivity) (by positivity)).ne') (h₀ Z).nonzero
  intro F t
  rw [windowMean,windowMass,e (t.insert _ _),z,high_ratio b h v]
  exact raw_response Z _

lemma match_rotate (W : Form (Slice.bare l M τ A V U))
    (p : 0 < τ) (b : 0 < B) (g : Frames M) (h : MatchedWindow W D B ε k (rotate g V₀)) :
    MatchedWindow W D B ε k V₀ := by
  have z : windowMass D τ B k (rotate g V₀) = windowMass D τ B k V₀ :=
    (D.closed (Slice.signed _ _) (by positivity)).inv _ _
  refine ⟨z.symm.trans_ne h.1,fun F t => ?_⟩
  rw [← h.2 F t,windowMean,windowMean,z,(D.closed (t.insert _ _) (by positivity)).inv]

end
end YMCS.Torus.Vacuum.Comparison
