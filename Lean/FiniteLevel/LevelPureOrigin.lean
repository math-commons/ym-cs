import LevelPureForward
/-!
# Control total variation by the absolute mass on the original grid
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
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

def origin (l : ℕ+) (n : ℕ) (M : Shape) (β : ℝ) (k : ℤ) :=
  Laws.start (Thermal.grid l M n) ((l.val:ℝ)^n*β) k

theorem origin_step (l : ℕ+) (M : Shape) (n : ℕ) (β : ℝ) (k : ℤ)
    (f : ∀ {N : Shape}, Laws N → ℝ) :
    f (origin l (n+1) M (β/l.val) k) = f (origin l n (fine l M) β k) := by
  have e : (l.val:ℝ) * (β/l.val) = β :=
    mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
  unfold origin
  rw [shift_grid,pow_succ,mul_assoc,e]

theorem mass_drop (I : Laws (fine l M)) (c : Cut l M) (h : 0 ≤ t) :
    (I.out c h).mass ≤ I.mass := by
  refine (Laws.contract c h I).trans ?_
  rw [← Laws.sure_mass]
  apply integral_mono ((Test.back _ h _).weight I.ia.norm) ((Test.sure _).weight I.ia.norm)
  exact fun U => mul_le_mul_of_nonneg_left ((Test.back _ h _).hi U) (norm_nonneg _)

theorem History.source (h : History P a δ p w s r k n M β C A₀ G I b d) :
    I.mass ≤ (origin l n M β k).mass ∧ b = outside s (origin l n M β k) := by
  induction h with
  | bare N hb route =>
    unfold origin
    rw [pow_zero,one_mul]
    exact ⟨le_rfl,rfl⟩
  | @step N β C A n G F I b d old B route E W core fiber fit guard hb ih =>
    rw [origin_step l N n β k Laws.mass,origin_step l N n β k (outside s)]
    exact ⟨(mass_drop I W.cut hb.le).trans ih.1,ih.2⟩

#print axioms origin_step
#print axioms mass_drop
#print axioms History.source

end YMCS.Level.PureGuard
