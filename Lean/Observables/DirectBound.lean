import DirectLoss

/-!
# The normalized nonlinear error is summable in the step number
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}
variable {r : Coefficients (subGrid l N i)}

open YMCS.ClassicalLift
variable {Z : Series (AngleSlot N)}


def rateFee (p : Setup l τ k) (H : ℝ) := errorFee p H * wardFee p

lemma rateFee_nonneg (p : Setup l τ k) (b : 0 ≤ H) : 0 ≤ rateFee p H :=
  mul_nonneg (error_pos p b) (zero_le_one.trans (le_max_left ..))

theorem TransferRow.error (v : TransferRow p B i o H r) (s : SingleChart p.t)
    (t : Narrow l p.t) (g : Continuation.Gate p.t) (e : Allow p q H G)
    (w : Steps p V B q d) (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i))
    (h : i < d) (c : 1 ≤ C) (a : Controlled p V i C) :
    ∃ R, PaysAt p i (priorSite l N i o.base) (beforeError p V B i o r) R ∧
      o.factor l ^ i * R ≤ rateFee p H * (1/2:ℝ)^i * C := by
  have link := w.potential b e.link h.le
  have z := one_le_pow₀ (n:=i) e.large
  have j := zero_le_one.trans z
  have u := v.piece s t w h X
  have Y := zero_lt_one.trans_le (atlasStage l N X i).big
  have D := error_pos p e.paid
  have W : 1 ≤ wardFee p := le_max_left ..
  have L := zero_le_one.trans W
  have m := zero_le_one.trans c
  by_cases p₀ : o.closed
  · have E := u.larger (div_mul_cancel₀ (errorFee p H) (pow_ne_zero 2 Y.ne')).symm.le
    obtain ⟨Z,f,x⟩ := Piece.plaquette g (b i h.le) (by simpa only [p₀] using E :
      Piece p (atlasStage l N X i) (V i) _ (_ / (atlasStage l N X i).b^2 *
        (atlasStage l N X i).b^2) True _)
    have l₁ := intermediate_ward c D z link (a.turn s t (b i h.le) j link) f
    rw [atlas_scale] at l₁
    refine ⟨_,⟨Z,l₁,x⟩,?_⟩
    calc
      _ = rateFee p H * (o.factor l ^ i * (G^i)^5 / ((l.val:ℝ)^i)^3) * C := by
        unfold rateFee
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (e.closed_gain i o) (rateFee_nonneg p e.paid)) m
  rw [eq_false p₀] at u
  obtain ⟨Z,f,x⟩ := u.link (b i h.le)
  have u₁ := f.bound (by positivity : 0 ≤ min 1 (G^i*(atlasStage l N X i).b⁻¹))
    (min_le_left ..) link
  have a₁ := u₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (min_le_right ..) 2) D)
  rw [atlas_scale] at a₁
  refine ⟨_,⟨Z,a₁,x⟩,?_⟩
  rw [o.exact_power l i p₀,mul_left_comm]
  have q₁ := (mul_le_mul_of_nonneg_left (e.open_gain i) D)
  exact q₁.trans ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D W)
    (by positivity : (0:ℝ) ≤ (1/2:ℝ)^i)).trans
      (le_mul_of_one_le_right (by positivity) c))

#print axioms rateFee_nonneg
#print axioms TransferRow.error

end YMCS.Marked.XJ.Match.Compatible.LocalLift
