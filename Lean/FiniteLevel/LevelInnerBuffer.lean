import LevelInnerChoice
/-!
# All sufficiently small local comparison moves stay inside the exact angular region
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

def collar (M : Shape) (u : ℝ) := Noise.region M ((4*u)^2/2)

theorem collar_step {U V : Field M} (hu : 0 < u₀)
    (a₀ : U ∈ collar M u₀) (q₀ : ∀ e, op.d (V e) (U e) ≤ u₀) :
    V ∈ collar M (2*u₀) := by
  intro x i j
  have c := Forest.face_change q₀ x i j
  have b : op.d (face U x i j) 1 ^ 2 = 2 * defect (face U x i j) := wilson_norm _
  have d : op.d (face V x i j) 1 ^ 2 = 2 * defect (face V x i j) := wilson_norm _
  have t : op.d (face U x i j) 1 ≤ 4*u₀ := by nlinarith only [hu,b,a₀ x i j]
  have m : 0 ≤ op.d (face V x i j) 1 := norm_nonneg _
  nlinarith only [d,m,c,t]

lemma defect_ball {x y : SU} (hz : 0 < z) (w₀ : defect (x*y⁻¹) ≤ z^2) :
    op.d x y ≤ 2*z := by
  have p : op.d (x*y⁻¹) 1 ^ 2 = 2 * defect (x*y⁻¹) := wilson_norm _
  have i : op.d x y = op.d (x*y⁻¹) 1 := by
    simpa using (op.right y⁻¹ x y).symm
  rw [i]
  nlinarith only [hz,p,w₀]

theorem Buffered.protected (f : Buffered P a h s δ p w r u₀ d m)
    (tall : Tall m M) {U V : Field M} (c : U ∈ collar M u₀)
    (q₀ : ∀ e, op.d (V e) (U e) ≤ u₀) : V ∈ tube M (h/2) :=
  f.room M tall (collar_step f.pos c q₀)

theorem Buffered.neighbors (f : Buffered P a h s δ p w r u₀ d m)
    (tall : Tall m M) {L : Finset (Site M × Axis)} {U W V : Field M}
    (hz : 0 < z) (price : 2*z ≤ u₀) (c : W ∈ collar M u₀)
    (fixed : ∀ i ∉ L, W i = U i)
    (b : ∀ i ∉ L, V i = U i) (k : ∀ i ∈ L, defect (V i * (W i)⁻¹) ≤ z^2) :
    V ∈ tube M (h/2) := by
  apply f.protected tall c
  intro i
  by_cases j : i ∈ L
  · exact (defect_ball hz (k i j)).trans price
  rw [b i j,fixed i j,op.zero]
  exact f.pos.le

#print axioms collar_step
#print axioms Buffered.neighbors

end YMCS.Level.PureGuard
