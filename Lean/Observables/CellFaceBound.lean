import CellRemainder

/-!
# Uniform face interpolation for all stationary Wilson histories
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


def AllFaces (τ μ H : ℝ) :=
  ∀ {l : ℕ+}, Odd l.val → 3 ≤ l.val →
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {Y : Torus.Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C Y → ∀ B : Branch l M β τ Y,
    ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ → FaceForm p B H

lemma larger_face {H : ℝ} (a : FaceForm p B q) (e : q ≤ H) : FaceForm p B H := by
  intro x i j u
  obtain ⟨w,t,z⟩ := a x i j u
  exact ⟨w,t.trans e,z⟩

theorem uniform_faces (ht : 0 < τ) :
    ∃ μ H : ℝ, 0 < μ ∧ 0 ≤ H ∧ AllFaces τ μ H := by
  obtain ⟨γ,J,pg,pj,w⟩ := spatial_kernel ht
  obtain ⟨μ,K,pm,pk,t⟩ := first_difference ht
  refine ⟨min μ (min 1 (γ/4)),max 0 (fee τ γ J K),by positivity,le_max_left _ _,?_⟩
  intro l o hl n M β C Y s B k p hr
  obtain ⟨r,b⟩ := le_min_iff.mp hr
  obtain ⟨e,f⟩ := le_min_iff.mp b
  have old := Assembly.Inputs.solved s
  refine larger_face (face_estimate ht old (t l o hl n M β C Y s B) pk r e pg pj f ?_)
    (le_max_right _ _)
  exact w (.advance (data old).1 (by omega))

lemma shrink_rep {P : Potential l M} {S : EdgeRows l M}
    (h : Representative B P S μ q) (e : r ≤ μ) : Representative B P S r q := by
  refine ⟨h.corner,fun i j => le_trans ?_ (h.row i j),h.identity⟩
  unfold Assembly.Smoothing.MatrixData.mass
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e dist_nonneg)) (abs_nonneg _)

lemma larger_link {H : ℝ} {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    (a : LinkForm p L q) (e : q ≤ H) : LinkForm p L H := by
  intro x i u
  obtain ⟨c,w,h,t,z⟩ := a x i u
  exact ⟨c,w,h,t.trans e,z⟩

#print axioms larger_face
#print axioms uniform_faces
#print axioms shrink_rep
#print axioms larger_link

end YMCS.Descent.Stokes
