import LevelReturnClose
/-!
# Eight terminal shapes suffice for the one-axis time comparison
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

def Eight (R : Shape3) : Prop :=
  R = little ∨ R = big ∨ R = (2,1,1) ∨ R = (4,1,1) ∨ R = (2,3,1) ∨ R = (4,3,1) ∨
    R = (2,3,3) ∨ R = (4,3,3)

theorem eight_faces (x : Eight R) : faces R ≤ 108 := by
  rcases x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [faces,little,big]

def eightCost (F : Logs) :=
  7*(F (4,1,1) - F (2,1,1)) + 4*(F (4,3,1) - F (2,3,1)) +
    (F (4,3,3) - F (2,3,3)) - 8*(F big - F little)

theorem eight_exact (S : Schedule) (k j : ℕ) :
    OneAxis.combo S k j = eightCost (S.logs k j) := by
  have c := S.rotation k j
  have x := c 2 1 1 (by decide) (by decide) (by decide)
  have y := c 1 2 1 (by decide) (by decide) (by decide)
  have z := c 2 2 1 (by decide) (by decide) (by decide)
  have u := c 2 1 2 (by decide) (by decide) (by decide)
  unfold OneAxis.combo eightCost big little
  dsimp only
  rw [Decimation.bill_log S k j (t:=2) (x:=1) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log S k j (t:=2) (x:=3) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log S k j (t:=2) (x:=3) (y:=3) (by decide) (by decide) (by decide),
    Decimation.bill_log S k j (t:=1) (x:=1) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log S k j (t:=1) (x:=2) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log S k j (t:=1) (x:=2) (y:=2) (by decide) (by decide) (by decide)]
  norm_num
  linarith only [x,y,z,u]

theorem eight_cost {F G : Logs} (e : ∀ R, Eight R → |F R - G R| ≤ ε) :
    eightCost F ≤ eightCost G + 40*ε := by
  unfold eightCost
  linarith only [(abs_le.mp (e little (by simp [Eight]))).2,
    (abs_le.mp (e big (by simp [Eight]))).1,
    (abs_le.mp (e (2,1,1) (by simp [Eight]))).1,
    (abs_le.mp (e (4,1,1) (by simp [Eight]))).2,
    (abs_le.mp (e (2,3,1) (by simp [Eight]))).1,
    (abs_le.mp (e (4,3,1) (by simp [Eight]))).2,
    (abs_le.mp (e (2,3,3) (by simp [Eight]))).1,
    (abs_le.mp (e (4,3,3) (by simp [Eight]))).2]

#print axioms eight_faces
#print axioms eight_exact
#print axioms eight_cost

end YMCS.Level.PureGuard
