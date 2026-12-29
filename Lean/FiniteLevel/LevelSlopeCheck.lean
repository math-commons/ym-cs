import LevelSlopeWindow
/-!
# A usable bound at every representative in a physical chart
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Slope
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread Quantity
variable {ε b : ℝ}
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
open Vacuum.Angular
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}
def Check (ε D : ℝ) (k : ℕ) {β : ℝ} {A : Field (fine l M) → ℝ}
    (E : Branch l M β 1 A) (I : Laws (fine l M)) (h δ t : ℝ) :=
  ∀ u : Space M, ‖u‖ ≤ h/2 →
    ∀ Z : Form (Slice.bare l M 1 (normalizedAction β A) (lift u) (E.center (lift u))),
      ∃ P, Quantity.Linear ε (δ/t) (2*(D*k/β)*(δ/t)) P ∧
        ∀ X ∈ Comparison.Window.balls l M (δ/t), varying Z I.a t X = Complex.exp (P X)

variable {D : ℝ} {k : ℕ}

theorem Check.value (eq : Check ε D k E I h δ (√(β/l.val))⁻¹)
    (hε : Source.Budget ε) (hp : 0 < β) (hd : 0 < δ) (inv : Slice.Admitted I.a)
    {u : Space M} (hu : ‖u‖ ≤ h/2)
    {L : Form (Slice.bare l M 1 (normalizedAction β A) (lift u) (E.center (lift u)))}
    (j : Identifies W L (√(β/l.val))⁻¹ (δ/(√(β/l.val))⁻¹)) :
    Factor ν W L I (β/l.val) (√(β/l.val))⁻¹ (δ/(√(β/l.val))⁻¹) (debit l M δ D β k) := by
  obtain ⟨P₀,w,e⟩ := eq u hu L
  have ps : 0 < β/l.val := by positivity
  have ht := inv_pos.mpr (Real.sqrt_pos.mpr ps)
  have z := window ν hε ht (div_pos hd ht) inv j w e
  rw [CubeTest.heat_eq ps,exact_loss ht hp (Seed.units ps)] at z
  exact z

#print axioms Check.value

end Slope

end YMCS.Level.PureGuard
