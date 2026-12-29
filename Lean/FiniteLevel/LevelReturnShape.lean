import LevelReturnEight
/-!
# A five-shape or eight-shape test on terminal capped integrals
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

lemma deficit_cost {F G : Logs} (e : ∀ R, Boxes R → |F R - G R| ≤ ε) :
    deficit F ≤ deficit G + 16*ε := by
  unfold deficit
  linarith only [(abs_le.mp (e little (by simp [FiveBox.Boxes]))).2,
    (abs_le.mp (e big (by simp [FiveBox.Boxes]))).1,
    (abs_le.mp (e triple (by simp [FiveBox.Boxes,Targets]))).2,
    (abs_le.mp (e sheet (by simp [FiveBox.Boxes,Targets]))).2,
    (abs_le.mp (e cube (by simp [FiveBox.Boxes,Targets]))).2]

def ShapeTest (g : Grid D θ K₀ l.val) (s h σ : ℝ) (d n : ℕ) :=
  ∃ F : Logs, exp (FiveBox.offset F) ≤ 3/4*((2*K₀:ℕ):ℝ) ∧
    ((2048 * deficit F ≤ tolerance (2*K₀) ∧
      ∀ R, Boxes R → ReadAt g s h σ d n F R) ∨
    (2048 * eightCost F ≤ tolerance (2*K₀) ∧
      ∀ R, Eight R → ReadAt g s h σ d n F R))

theorem ShapeTest.jensen (hk : 16 ≤ K₀) (w₀ : slack K₀ ≤ tolerance (2*K₀))
    (u : Ready g (s/2) σ) (test : ShapeTest g s h σ d n) :
    Jensen (g.scheme.logs K₀ n) (2*K₀) := by
  obtain ⟨F,y,(⟨o,a⟩|⟨o,a⟩)⟩ := test
  · have e := fun R z => (a R z).close hk w₀ u
    refine ⟨count_close (e little (by simp [FiveBox.Boxes])) (e big (by simp [FiveBox.Boxes])) y,?_⟩
    have t := deficit_cost e
    unfold accuracy at t
    linarith only [o,t,tol_pos (2*K₀)]
  have e := fun R z => (a R z).close hk w₀ u
  refine ⟨count_close (e little (by simp [Eight])) (e big (by simp [Eight])) y,?_⟩
  have t := eight_cost e
  have j := OneAxis.dominates g.scheme K₀ n
  rw [eight_exact] at j
  unfold accuracy at t
  linarith only [o,t,j,tol_pos (2*K₀)]

theorem shape_boxes (hk : 16 ≤ K₀) (w₀ : slack K₀ ≤ tolerance (2*K₀))
    (u : Ready g (s/2) σ) (test : ∃ᶠ n in atTop, ShapeTest g s h σ d n) :
    g.scheme.Boxes K₀ (2*K₀) :=
  Schedule.JensenTest.boxes (test.mono (fun _ t => t.jensen hk w₀ u))

#print axioms deficit_cost
#print axioms ShapeTest.jensen
#print axioms shape_boxes

end YMCS.Level.PureGuard
