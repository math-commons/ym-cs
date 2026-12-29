import LocalTarget

/-!
# Separating two real matrix identities from analytic gauge realization
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}
open YMCS.Marked.XJ.Match.Compatible
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {N : Shape} {q H G : ℝ}
variable {J K : Type} [Fintype J] [Fintype K]
open YMCS.Marked.XJ.Match.Compatible.LocalLift renaming diagonal → diagMass


def transposeRows (S : EdgeRows l M) (v : AngleSlot M) (z : AngleSlot (fine l M)) := S z.1 z.2 v

lemma aligned_of_rep {P : Potential l M} {S : EdgeRows l M} (e : Representative B P S μ q) :
    Aligned B (transposeRows S) := by
  intro v z
  rw [← unrotated_face B P S e]
  rfl

def Interpolation (l : ℕ+) (τ Z μ : ℝ) :=
  ∃ H : ℝ, 0 ≤ H ∧
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {Y : Torus.Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C Y → ∀ B : Branch l M β τ Y,
    ∃ P S, Representative B P S μ (Z/l.val) ∧
      ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ →
        LinkForm p (transposeRows S) H ∧ FaceForm p B H

def chartFee (Z : ℝ) := Real.exp 3 * Z + 1

def Realization (p : Setup l τ k) (Z μ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {Y T : Torus.Field (fine l M) → ℝ}
    {B : Branch l M β τ Y} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}, ClassicalEdge p B E U →
    ∀ P S, Representative B P S μ (Z/l.val) →
    ∃ X, InFrame p U X ∧ X 1 = 0 ∧
      (∀ e x i, LocalRead p (parent l M x) (chartFee Z/l.val) (angleEntry X e x i)) ∧
      samples p X = transposeRows S

lemma both_inputs {Z : ℝ} (c : Interpolation l τ Z μ) (h : Realization p Z μ)
    (r : p.s₂.r ≤ μ) : RealTests p (chartFee Z) := by
  obtain ⟨H,m,t⟩ := c
  refine ⟨H,m,?_⟩
  intro M β Y T B E U e
  obtain ⟨n,C,s⟩ := e.origin
  obtain ⟨P,S,j,w⟩ := t s B
  obtain ⟨X,v,g,y,a⟩ := h e P S j
  obtain ⟨z,b⟩ := w p r
  exact ⟨b,X,v,g,y,a.symm ▸ aligned_of_rep j,a.symm ▸ z⟩

#print axioms aligned_of_rep
#print axioms both_inputs

end YMCS.Descent.First
