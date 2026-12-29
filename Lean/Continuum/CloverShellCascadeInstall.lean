import CloverShellCascadeGlobal
/-! Transport the actual nodes and intrinsic subtractions through the shape equality. -/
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

open YMCS.Marked.Replicas YMCS.Marked.Shell.Unpaired
open Slice.Continuation.Combined.Axial.RegularCover
variable {q : Mesh 1} {X : Samples n} {L θ : ℝ}

def transferNodes (h : N = M) (x : Fin n → Site N) : Fin n → Site M := h ▸ x

lemma transfer_distance (h : N = M) (x : Fin n → Site N) (i j : Fin n) :
    dist (locate (transferNodes h x i)) (locate (transferNodes h x j)) =
    dist (locate (x i)) (locate (x j)) := by subst M; rfl

lemma transfer_read (h : N = M) (x : Fin n → Site N) (a : Fin n → Torus.Label)
    (β t : ℝ) (k : ℤ) :
    prodMean β k (fun i => localQ t β k (a i) (x i)) =
      prodMean β k (fun i => localQ t β k (a i) (transferNodes h x i)) := by subst M; rfl

lemma transfer_mean (h : N = M) (x : Fin n → Site N) (i : Fin n) (a : Torus.Label)
    (β : ℝ) (k : ℤ) :
    target β k a (transferNodes h x i) = target β k a (x i) := by subst M; rfl

variable {o : Observation 1 n}
def FirstStep.signal (d : FirstStep l τ k K r ε c o.grid) (a : Fin n → Torus.Label)
    (p : 0 ≤ cooling l o.grid/τ) :=
  shiftSignal univ (transferNodes d.shape o.node) a
    (fun i => target (beta 1 o.grid.a) k (a i) (o.node i))
    d.win τ (cooling l o.grid) p k o.grid.a

lemma read_transport (h : o.grid.sides = fine l M) (a : Fin n → Torus.Label) (k : ℤ) :
    localRead k a o = expectation (l.val*cooling l o.grid) k
      (resWord univ (transferNodes h o.node) a
        (fun i => target (beta 1 o.grid.a) k (a i) (o.node i))
        (l.val*cooling l o.grid) o.grid.a) := by
  rw [localRead,transfer_read h,cooling_eq]
  unfold resWord
  simp only [prodMean,localQ,transfer_mean]

end
end YMCS.Torus.Vacuum.Comparison
