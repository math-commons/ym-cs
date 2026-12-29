import CloverShellRotorUniform
/-! Exact identities for conditional marks in the Haar variables. The same scalar and representative serve all subtraction points. -/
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

def muAt (D : Window l M) (τ B : ℝ) (k : ℤ) (V : Field M)
    (x : Site (fine l M)) (a : Label) :=
  windowMean D τ B k V (fun Y => Torus.Y (l.val*B) Y x a)

def momentAt (D : Window l M) (τ B : ℝ) (k : ℤ) (V : Field M)
    (S : Finset I) (x : I → Site (fine l M)) (a : I → Label) :=
  windowMean D τ B k V (fun Y => ∏ i ∈ S,
    (Torus.Y (l.val*B) Y (x i) (a i) - muAt D τ B k V (x i) (a i)))

variable {W}

lemma MatchedWindow.mean (h : MatchedWindow W D B ε k V₀)
    (x : Site (fine l M)) (a : Label) :
    muAt D τ B k V₀ x a = localMean W k B ε x a :=
  h.2 _ ⟨Y_continuous _ _ _,fun g Y => Y_rotated g Y _ _ _⟩

lemma MatchedWindow.product (h : MatchedWindow W D B ε k V₀)
    (S : Finset I) (x : I → Site (fine l M)) (a : I → Label) :
    momentAt D τ B k V₀ S x a = response W k B ε (centeredAt W k B ε S x a) := by
  unfold momentAt
  simp only [h.mean]
  refine h.2 _ ⟨continuous_finsetProd _ (fun _ _ =>
    (Y_continuous _ _ _).sub continuous_const),?_⟩
  intro g Y
  simp only [Y_rotated]

end
end YMCS.Torus.Vacuum.Comparison
