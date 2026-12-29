import CellFaceBound

/-!
# Removing the face hypothesis from the fixed-volume continuum criterion
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}


def LinkInterpolation (l : ℕ+) (τ Z μ : ℝ) :=
  ∃ H : ℝ, 0 ≤ H ∧
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {Y : Torus.Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C Y → ∀ B : Branch l M β τ Y,
    ∃ P S, Representative B P S μ (Z/l.val) ∧
      ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ → LinkForm p (transposeRows S) H

def UniformLinks (τ : ℝ) :=
  ∃ Z L : ℝ, 0 ≤ Z ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ : ℝ, 0 < μ ∧ LinkInterpolation l τ Z μ

theorem full_interpolation (ht : 0 < τ) (h : UniformLinks τ) : UniformInterpolation τ := by
  obtain ⟨Z,L,z,t⟩ := h
  obtain ⟨γ,H,g,_,w⟩ := uniform_faces ht
  refine ⟨Z,L,z,?_⟩
  intro l o hl bl
  obtain ⟨μ,m,G,pg,a⟩ := t l o hl bl
  refine ⟨min μ γ,by positivity,max G H,pg.trans (le_max_left _ _),?_⟩
  intro n M β C Y s B
  obtain ⟨P,S,u,b⟩ := a s B
  refine ⟨P,S,shrink_rep u (min_le_left _ _),?_⟩
  intro k p r
  obtain ⟨e,f⟩ := le_min_iff.mp r
  exact ⟨larger_link (b p e) (le_max_left _ _),
    larger_face (w o (by omega) s B p f) (le_max_right _ _)⟩

theorem clover_limit (ht : 0 < τ) (s : UniformLinks τ) (x : UniformCharts τ)
    (k : ℤ) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) : FixedTorusLimit g k R :=
  fixed_torus ht (full_interpolation ht s) x k hg hr

#print axioms full_interpolation
#print axioms clover_limit

end YMCS.Descent.Stokes
