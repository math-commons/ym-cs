import SchurDefect
/-!
# Telescoping local quadratic errors along the actual Gaussian comparison
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open MeasureTheory ProbabilityTheory
namespace Frame
variable {τ β : ℝ} {L : ℕ+} {C : Schur.Cov (cube L)}
variable {s : Frame τ (cube L) β C} {F : Config L → ℂ} {z : ℂ} {b : ℝ}

inductive Trace (τ : ℝ) : {L : ℕ+} → {β : ℝ} → {C : Schur.Cov (cube L)} →
    Frame τ (cube L) β C → (Config L → ℂ) → ℂ → ℝ → Prop where
  | stop {L : ℕ+} {β : ℝ} {C : Schur.Cov (cube L)} {s : Frame τ (cube L) β C}
      {F : Config L → ℂ} {z : ℂ} {b : ℝ}
      (h : ‖s.avg F - z‖ ≤ b) : Trace τ s F z b
  | move {L l : ℕ+} {β : ℝ} {C : Schur.Cov (fine l (cube L))}
      {A : YMCS.Torus.Field (fine l (cube L)) → ℝ}
      {B : Branch l (cube L) β τ A} {old : Solved τ (fine l (cube L)) β C A}
      {ht : 0 < τ}
      {W : Form (Slice.bare l (cube L) τ (normalizedAction β A) 1 1)} {l3 : 3 ≤ l.val}
      {s : Frame τ (cube L) (β/l.val) (Schur.step l (cube L) τ C)}
      {F : Config (l*L) → ℂ} {G : Config L → ℂ} {z : ℂ} {b d : ℝ}
      (f : (extend B old ht W l3 s).Good F)
      (g : s.Good G)
      (e : Error L (β/l.val) τ (fun x => Route.kernel B W F x - G x) d)
      (next : Trace τ s G z b) :
      Trace τ (L:=l*L) (extend B old ht W l3 s) F z (d+b)

theorem Trace.bound (t : Trace τ s F z b) : ‖s.avg F - z‖ ≤ b := by
  induction t with
  | stop h => exact h
  | @move L l β C A B old ht W l3 s F G z b d f g e next ih =>
    erw [disintegrate B old ht W l3 s f.1 f.2]
    have h := dist_triangle (s.avg (Route.kernel B W F)) (s.avg G) z
    simp only [dist_eq_norm] at h
    exact h.trans (add_le_add (s.compare ht g e) ih)

end Frame

#print axioms Frame.Trace.bound

end YMCS.Curvature.Block
