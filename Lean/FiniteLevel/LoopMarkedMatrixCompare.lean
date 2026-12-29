import LoopMarkedMatrixRow
/-!
# Removing a common variance factor in the full incident Taylor norm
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
lemma scale_atom (m : J →₀ ℕ) (a : ℝ) (z : ℂ) :
    a • atom m z = atom m ((a:ℂ)*z) := by
  apply YMCS.Degrees.same
  intro k
  rw [AbsoluteSeries.scale,readAtom,readAtom,Complex.real_smul]
  split <;> simp

lemma sub_atom (m : J →₀ ℕ) (z u : ℂ) :
    atom m z - atom m u = atom m (z-u) := by
  apply YMCS.Degrees.same
  intro k
  have e (Y V : Series J) : entry k (Y-V) = entry k Y - entry k V := map_sub (projection k) Y V
  rw [e,readAtom,readAtom,readAtom]
  split <;> simp

lemma subtract_scaled (N : Shape) (i : Fin n) (a : ℝ)
    (c d : Fin n → ℂ) (q p : Fin n → Fin n → ℂ)
    (h : ∀ j, q i j = (a:ℂ)*p i j) :
    block N c q i - a • block N d p i = atom (degree N i) (c i - (a:ℂ)*d i) := by
  rw [block,block,smul_add,smul_add,smul_sum]
  simp only [scale_atom,h,mul_div_assoc]
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,sub_atom]

lemma cost_compare (w : Weight (J →₀ ℕ)) (X Y : Series J)
    {a p b c : ℝ} (ha : 1/2 ≤ a) (hc : |1-a| ≤ c)
    (hx : cost w X ≤ p) (hy : cost w (X - a • Y) ≤ b) :
    cost w (X - Y) ≤ 2 * (b + c * p) := by
  have g : a • (X - Y) = (X - a • Y) + (a-1) • X := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  have h := addCost w (X - a • Y) ((a-1) • X)
  rw [← g,scaleCost,scaleCost,abs_sub_comm a] at h
  have k := h.trans (add_le_add hy (mul_le_mul hc hx (SpatialCost.nonneg _ _)
    ((abs_nonneg _).trans hc)))
  linarith [mul_le_mul_of_nonneg_right (ha.trans (le_abs_self _)) (SpatialCost.nonneg w (X - Y))]

lemma retain_all (Y : Series J) : retain (fun _ => True) Y = Y := by
  apply YMCS.Degrees.same
  intro m
  rw [retain_entry,if_pos trivial]

#print axioms scale_atom
#print axioms sub_atom
#print axioms subtract_scaled
#print axioms cost_compare
#print axioms retain_all
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
