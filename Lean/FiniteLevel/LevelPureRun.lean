import LevelPureHistory
/-!
# Manufacture real guarded histories at every depth and level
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
variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

theorem Band.lift (f : Band P a δ p w m s r) (k : ℤ)
    (route : P.Has n M β C A₀ G) (hb : 0 < β) (hm : Tall m M) :
    ∃ I b d, History P a δ p w s r k n M β C A₀ G I b d := by
  unfold Plan.Has at route
  induction route with
  | first N h v => exact ⟨_,_,_,.bare _ h (.first _ h v)⟩
  | @next N β C A n G F prev B step ok price ih =>
    have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.prop
    have pb : 0 < β := (div_pos_iff_of_pos_right hp).mp hb
    have tall : Tall m (fine l N) := fun i =>
      (hm i).trans (Nat.le_mul_of_pos_left _ l.prop)
    obtain ⟨I,b,d,h⟩ := ih pb tall
    have post : P.Has (n+1) N (β/l.val) (Schur.step l N 1 C) B.output F :=
      .next prev B step ok price
    obtain ⟨E,W,c,j,o⟩ := f.room.step (B:=B) prev post (√(β/l.val))⁻¹
      (inv_pos.mpr (sqrt_pos.mpr hb))
    exact ⟨_,_,_,.step h B post c j o (f.choose hm o) hb⟩

theorem Band.run (f : Band P a δ p w m s r) (k : ℤ) (n : ℕ)
    (hb : 0 < β) (hm : Tall m M) :
    ∃ C A G I b d, History P a δ p w s r k n M β C A G I b d := by
  obtain ⟨C,A,G,z⟩ := P.runs n M β hb
  exact ⟨C,A,G,f.lift k z hb hm⟩

#print axioms Band.lift
#print axioms Band.run

end YMCS.Level.PureGuard
