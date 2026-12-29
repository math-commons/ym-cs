import LevelVarySigned
/-!
# A four-corner plane inequality for actual traces through the central box
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}

def planeCost (F : Logs) :=
  F (2,1,1) + 2 * F (2,3,1) + F (2,3,3) - 4 * F big

theorem plane_nonneg (B : Schedule) (k j : ℕ) : 0 ≤ planeCost (B.logs k j) := by
  have a₁ := (B.positive_line k j 2 2).2
  have a₂ := (B.positive_line k j 2 1).2
  have a₃ := (B.positive_line k j 2 3).2
  have c := B.rotation k j
  unfold ConvexMesh.lineBend at a₁ a₂ a₃
  unfold planeCost big
  linarith only [a₁,a₂,a₃,c 2 2 1 (by decide) (by decide) (by decide),
    c 2 2 3 (by decide) (by decide) (by decide),c 2 1 1 (by decide) (by decide) (by decide),
    c 2 1 3 (by decide) (by decide) (by decide),c 2 3 1 (by decide) (by decide) (by decide),
    c 2 3 3 (by decide) (by decide) (by decide),
    B.exchange_logs k j (t:=2) (x:=1) (y:=3) (by decide) (by decide) (by decide)]

def coverCost (F : Logs) :=
  8 * F little + 7 * F (4,1,1) + 4 * F (4,3,1) + F (4,3,3) +
    F (2,1,1) + 12 * F (2,3,1) + 7 * F (2,3,3) - 40 * F big

theorem cover_nonneg (B : Schedule) (k j : ℕ) : 0 ≤ coverCost (B.logs k j) := by
  have h := OneAxis.dominates B k j
  rw [eight_exact] at h
  have v : ∀ G, coverCost G = eightCost G + 8 * planeCost G := by
    intro G
    unfold coverCost planeCost eightCost
    ring
  rw [v]
  linarith only [B.deficit_nonneg k j,h,plane_nonneg B k j]

#print axioms plane_nonneg
#print axioms cover_nonneg

end YMCS.Level.PureGuard
