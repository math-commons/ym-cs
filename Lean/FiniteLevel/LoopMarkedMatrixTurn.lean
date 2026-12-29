import LoopMarkedMatrixLie
/-!
# Conjugation only on the radial germ suffices for an intertwining derivative
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable {ι : Type} {U : (ι → T) → SU} {V : (ι → T) →ₗ[ℝ] Block}

lemma turn_jet {m : ℝ → Block} {v : Block} (h : Jet m v) (g : SU) :
    Jet (fun z => g.val * m z * (g⁻¹).val) (g.val * v * (g⁻¹).val) := by
  refine ⟨by simp [h.1,YMCS.Torus.mul_inv],?_⟩
  have f (i j : Color) : HasDerivAt (fun z => (g.val * m z) i j) ((g.val * v) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (h.2 k j).const_mul _
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (f i k).mul_const _

def RadialRotation (U : (ι → T) → SU) :=
  ∀ g X, ∀ᶠ z : ℝ in 𝓝 0,
    (U (z • act g X)).val = g.val * (U (z • X)).val * (g⁻¹).val

variable (h : LinearReading U V) (rot : RadialRotation U)
include h rot

lemma turn_derivative (g : SU) (X : ι → T) :
    V (act g X) = g.val * V X * (g⁻¹).val := by
  ext i j
  apply ((h (act g X)).2 i j).unique
  refine ((turn_jet (h X) g).2 i j).congr_of_eventuallyEq ?_
  filter_upwards [rot g X] with z hz
  exact congrArg (fun m : Block => m i j) hz

theorem turns (e : ℝ) : natural (e • unpackRow h) := by
  intro g X
  simp only [LinearMap.smul_apply,map_smul]
  apply congrArg (e • ·)
  apply Colour.faithful
  change Colour.lie (Colour.unpack (V (act g X))) =
    Colour.lie (Colour.turn g (Colour.unpack (V X)))
  rw [Colour.represent,unpacks h,unpacks h,turn_derivative h rot]

theorem has_row (p : 0 < ε) : HasRow ε U (ε⁻¹ • unpackRow h) := by
  refine ⟨turns h rot _,fun X => ?_⟩
  rw [LinearMap.smul_apply,smul_inv_smul₀ p.ne']
  change Jet _ (Colour.lie (Colour.unpack (V X)))
  rw [unpacks h]
  exact h X

#print axioms turn_jet
#print axioms turn_derivative
#print axioms turns
#print axioms has_row
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
