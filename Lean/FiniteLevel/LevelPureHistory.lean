import LevelPureCost
/-!
# A signed and paired history over the same stationary orbit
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox

inductive History (P : Plan l 1) (a δ p w s r : ℝ) (k : ℤ) :
    ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) → Dens M →
      Laws M → ℝ → ℝ → Prop where
  | bare (M : Shape) {β : ℝ} {G : Dens M} (hb : 0 < β)
      (route : P.Has 0 M β (Schur.wilson M) (fun U => β * Torus.energy U) G) :
      History P a δ p w s r k 0 M β (Schur.wilson M) (fun U => β * Torus.energy U) G
        (Laws.start M β k) ‖asDensity (Laws.start M β k) -
          asDensity (capLaw s (Laws.start M β k))‖ 0
  | step {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {n : ℕ} {G : Dens (fine l M)} {F : Dens M} {I : Laws (fine l M)} {b d : ℝ}
      (old : History P a δ p w s r k n (fine l M) β C A G I b d)
      (B : Branch l M β 1 A)
      (route : P.Has (n+1) M (β/l.val) (Schur.step l M 1 C) B.output F)
      {E : Branch l M β 1 (candidate n P.t β A G)} {W : Comparison.Window l M}
      (core : KernelAt P n G F B E)
      (fiber : Physical E W p (√(β/l.val))⁻¹ δ)
      (fit : Fits W p w a)
      (guard : Guards W a s r) (pos : 0 < β/l.val) :
      History P a δ p w s r k (n+1) M (β/l.val) (Schur.step l M 1 C) B.output F
        (I.out W.cut pos.le) b (d + loss l M a r (β/l.val) I)

variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

theorem History.endpoints (h : History P a δ p w s r k n M β C A₀ G I b d) :
    P.Has n M β C A₀ G ∧ I.good ∧ 0 < β := by
  induction h with
  | bare M hb route => exact ⟨route,Laws.initial _ _ _,hb⟩
  | step _ _ route _ _ _ _ hb ih => exact ⟨route,Laws.holds ih.2.1 _ _,hb⟩

#print axioms History.endpoints

end YMCS.Level.PureGuard
