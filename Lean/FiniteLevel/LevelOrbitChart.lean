import LevelOrbitPair
/-!
# Summing the translated angular rows at all anchors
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
def spunChart (V : Field M) (ρ : ℝ) : Fin 4 → Config M :=
  fun p i => divide ρ (turnPoint V p) i

def Local (U : Field M) (o : Site M) (t b : ℝ) :=
  ∀ e : Site M × Axis, (op.d (U e) 1)^2 ≤ exp (t/2 * dist (locate o) (locate e.1)) * b

lemma quad (rad : Radius ρ h r) (small : Small (3*r) V) (hy : 0 < ρ)
    (bound : Local V o t b) : Quad (spunChart V ρ) o t ((2/ρ)^2*b) := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    simpa [spunChart] using scaled_bound (δ:=1) hy
      (by simpa using (rad.spin small p).1 : ‖turnPoint V p‖ ≤ 1*ρ) i
  · intro i
    simp [spunChart,← Complex.ofReal_sum,turnPoint_zero]
  · intro p i
    simpa [spunChart] using rad.weight small hy (t:=t/2) (x:=o) bound p i

lemma spins_off (ρ : ℝ) (off : ∀ e : Site M × Axis, e.1 ≠ o → U e = V e) :
    Off (spunChart U ρ) (spunChart V ρ) o := by
  intro p i hi
  change ((ρ⁻¹ * Angular.get (spinUp (palette p) (U i.1)) i.2 : ℝ) : ℂ) =
    ((ρ⁻¹ * Angular.get (spinUp (palette p) (V i.1)) i.2 : ℝ) : ℂ)
  rw [off _ hi]

theorem chart (rad : Radius ρ h r) (s₁ : Small (3*r) U) (s₂ : Small (3*r) V)
    (hy : 0 < ρ) (ht : 0 < t) (b₁ : Local U o t b) (b₂ : Local V o t b) (hb : 0 ≤ b)
    (off : ∀ e : Site M × Axis, e.1 ≠ o → U e = V e)
    (hk : 0 ≤ K) (g : pays ht.le K G) :
    ‖∑ p, (chartSum ρ G (turnPoint U p) - chartSum ρ G (turnPoint V p))‖ ≤
      8*((2/ρ)^2*b)*Mixed.volume (t/2)*K := by
  unfold chartSum SeriesGradient.total
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun x _ => (row ht (by positivity : 0 ≤ (2/ρ)^2*b)
    (quad rad s₁ hy b₁) (quad rad s₂ hy b₂) (spins_off ρ off) x (G x)).trans
      (mul_le_mul_of_nonneg_left (g x) (by positivity))).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (YMCS.Peak.Lattice.site_budget (half_pos ht) o) (by positivity)) hk

#print axioms chart

end Orbit

end YMCS.Level.PureGuard
