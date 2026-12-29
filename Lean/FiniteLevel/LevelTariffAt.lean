import LevelTariffWindow
/-!
# High factor at a physical representative after the scale change
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Tariff
open Slope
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

variable {x D : ℝ} {k : ℕ}
def fee (x : ℝ) (l : ℕ+) (M : Shape) (δ D β : ℝ) (k : ℕ) :=
  (Fintype.card (Free l M):ℝ) * (2*x+48*δ^2*D^2*k^2/((l.val:ℝ)*β))

theorem convert_fee (ht : 0 < t) (hb : 0 < β) (u : OutputUnits β l t) (D δ : ℝ) (k : ℕ) :
    Tariff.allowance x l M (2*(D*k/β)*(δ/t)) = fee x l M δ D β k := by
  unfold Tariff.allowance fee
  unfold OutputUnits at u
  rw [← u]
  field_simp
  ring

theorem physical (pos : 0 < x) (low : x ≤ 1/2) (eq : Slope.Check (x*ε) D k E I h δ (√(β/l.val))⁻¹)
    (hε : Source.Budget ε) (hp : 0 < β) (hd : 0 < δ) (inv : Slice.Admitted I.a)
    {u : Space M} (hu : ‖u‖ ≤ h/2)
    {L : Form (Slice.bare l M 1 (normalizedAction β A) (lift u) (E.center (lift u)))}
    (j : Identifies W L (√(β/l.val))⁻¹ (δ/(√(β/l.val))⁻¹)) :
    Factor ν W L I (β/l.val) (√(β/l.val))⁻¹ (δ/(√(β/l.val))⁻¹) (fee x l M δ D β k) := by
  obtain ⟨P₀,w,e⟩ := eq u hu L
  have ps : 0 < β/l.val := by positivity
  have ht := inv_pos.mpr (Real.sqrt_pos.mpr ps)
  have z := transfer ν hε pos low ht (div_pos hd ht) inv j w e
  rw [CubeTest.heat_eq ps,convert_fee ht hp (Seed.units ps)] at z
  exact z


#print axioms convert_fee
#print axioms physical

end Tariff

end YMCS.Level.PureGuard
