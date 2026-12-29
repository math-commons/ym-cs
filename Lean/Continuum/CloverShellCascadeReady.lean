import CloverShellCascadeAccess
/-! Every moving separated observation eventually has bounded true subtractions and usable separation. -/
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

def cooling (l : ℕ+) (q : Mesh 1) := beta 1 q.a / l.val

lemma cooling_eq (l : ℕ+) (q : Mesh 1) : l.val * cooling l q = beta 1 q.a :=
  mul_div_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)

lemma cool_limit {L : Period} (l : ℕ+) :
    Tendsto (cooling l) (approach thermalNode L) atTop := by
  have z : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  exact (large_beta (r := id) z.fst_nhds).atTop_div_const (by positivity : (0:ℝ) < l.val)

def Prepared (l : ℕ+) (k : ℤ) (H δ : ℝ) (o : Observation 1 n) :=
  (∀ (a : Torus.Label) (x : Site o.grid.sides), ‖target (beta 1 o.grid.a) k a x‖ ≤ H) ∧
  ∀ i j : Fin n, i ≠ j → δ * cooling l o.grid ≤
    dist (locate (o.node i)) (locate (o.node j))

theorem prepare (l : ℕ+) (k : ℤ) {X : Samples n} (h : X ∈ separated n) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ ∀ᶠ o in approach fieldNode X, Prepared l k H δ o := by
  obtain ⟨H,z,w⟩ := signed_centers k (L := X.1) h.1
  obtain ⟨δ,p,q⟩ := path_floor h
  refine ⟨H,δ*l.val,z,by positivity,?_⟩
  filter_upwards [(grid_tends X).eventually w,q] with o b t
  refine ⟨b,fun i j e => ?_⟩
  rw [mul_assoc,cooling_eq]
  exact t i j e

end
end YMCS.Torus.Vacuum.Comparison
