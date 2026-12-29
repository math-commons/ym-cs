import CloverShellCascadeEstimate
import CloverShellCascadeFirst
/-! Use the same window on a mesh for every diagonal test and every word. -/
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

open YMCS.Marked.Cyclic

structure Rule (l : ℕ+) (τ : ℝ) (k : ℤ) where
  K : ℝ
  r : ℝ
  ε : ℝ
  c : ℝ
  pos : 0 < K
  rate : 0 < r
  loss : 0 < ε
  time : 0 < τ
  run : Supply l τ k K r ε c

theorem rules (hl : 2 ≤ l.val) (ht : 0 < τ) (k : ℤ) : Nonempty (Rule l τ k) := by
  obtain ⟨K,r,a,b,h⟩ := access_supply hl ht
  obtain ⟨c,_,w⟩ := h k (1/20) (by norm_num) (by norm_num)
  exact ⟨K,r,1/20,c,a,b,by norm_num,ht,w⟩

namespace Rule
variable (R : Rule l τ k)

def live (q : Mesh 1) := Nonempty (FirstStep l τ k R.K R.r R.ε R.c q)

def step {q : Mesh 1} (h : R.live q) := Classical.choice h

include R in
lemma valid (q : Mesh 1) : 0 ≤ cooling l q / τ :=
  div_nonneg (div_nonneg (beta_pos q).le (by positivity)) R.time.le

def word (a : Fin n → Torus.Label) (o : Observation 1 n) :=
  if h : R.live o.grid then (R.step h).signal (o := o) a (R.valid o.grid) else 0

def lossRatio (q : Mesh 1) :=
  if h : R.live q then outRatio (R.step h).win τ (cooling l q) k else 0

def first (q : Mesh 1) :=
  if h : R.live q then
    routed (R.step h).win τ (cooling l q) (R.valid q) k
      (Q q.a (beta 1 q.a) k q.ref (diag 0) 0)
      (fun V => (muAt (R.step h).win τ (cooling l q) k V 0 (diag 0) -
        Torus.center (beta 1 q.a) k q.ref (diag 0))/(q.a:ℂ)^3)
  else 0

end Rule

end
end YMCS.Torus.Vacuum.Comparison
