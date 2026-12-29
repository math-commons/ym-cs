import DirectNext

/-!
# The normalized link and plaquette estimates for an entire stationary interval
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


def SequenceRows (p : Setup l τ k) (B : Moves l N) (d : ℕ) (H : ℝ) :=
  ∀ i < d, ∀ o, ∃ r, TransferRow p B i o H r

lemma start_control (s : SingleChart p.t) (t : Narrow l p.t)
    (h : StageRead p (atlasStage l N X 0) (V 0)) :
    Controlled p V 0 (unitFee p) := by
  intro o
  rw [pow_zero,div_one]
  obtain ⟨F,a,c⟩ := o.cost s t
  exact input_series h (W:=rowCost p 0 N o.base)
    ⟨o.base,F,1,zero_le_one,fun _ => (one_mul _).symm.le,by rw [one_mul];exact a,c⟩

def boundAt (p : Setup l τ k) (H : ℝ) (i : ℕ) :=
  Ward.Curvature.factorAt (increase p H) (1/2) i * unitFee p

def intervalBound (p : Setup l τ k) (H : ℝ) :=
  Real.exp (increase p H * (1-(1/2:ℝ))⁻¹) * unitFee p

lemma at_le (p : Setup l τ k) (h : 0 ≤ H) (i : ℕ) :
    1 ≤ boundAt p H i ∧ boundAt p H i ≤ intervalBound p H := by
  have e := increase_nn p h
  exact ⟨one_le_mul_of_one_le_of_one_le (Ward.Curvature.factor_pos e (by norm_num) _) (le_max_left ..),
    mul_le_mul_of_nonneg_right (cap_factor e (by norm_num) (by norm_num) i) (unitFee_pos p).le⟩

lemma advance (p : Setup l τ k) (H : ℝ) (i : ℕ) :
    nextLimit p H (boundAt p H i) i = boundAt p H (i+1) := by
  unfold nextLimit boundAt Ward.Curvature.factorAt
  rw [prod_range_succ]
  ring

theorem SequenceRows.interval (r : SequenceRows p B d H)
    (s : SingleChart p.t) (t : Narrow l p.t) (g : Continuation.Gate p.t)
    (e : Allow p q H G) (w : Steps p V B q d)
    (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i))
    (a : i ≤ d) : Controlled p V i (intervalBound p H) := by
  have v : Controlled p V i (boundAt p H i) := by
    induction i with
    | zero =>
      simpa [boundAt,Ward.Curvature.factorAt] using start_control s t (b 0 (Nat.zero_le _))
    | succ i ih =>
      rw [← advance]
      exact (ih (Nat.le_of_succ_le a)).next (at_le p e.paid i).1 s t g e w b a (r i a)
  intro o
  exact (v o).inc (div_le_div_of_nonneg_right (at_le p e.paid i).2
    (pow_nonneg (o.positive l).le _))

def finalBound (p : Setup l τ k) (H : ℝ) :=
  intervalBound p H + localFee p * (intervalBound p H)^2

theorem Controlled.smooth (v : Controlled p V d (intervalBound p H))
    (s : SingleChart p.t) (t : Narrow l p.t)
    (b : StageRead p (atlasStage l N X d) (V d)) :
    SmoothRows p (finalBound p H) d (V d) (X d) := by
  have c : 0 < intervalBound p H := mul_pos (Real.exp_pos _) (unitFee_pos p)
  have h : intervalBound p H ≤ finalBound p H :=
    le_add_of_nonneg_right (mul_nonneg (fee_nonneg p) (sq_nonneg _))
  have w := v.link s b
  refine ⟨b.entries,?_,v.turn s t b c.le w,?_⟩
  · intro a x j
    exact (enlarge w h a x j).trans (min_le_right ..)
  intro i j a c x u
  have r := v (.delta x i j a c u)
  obtain ⟨Z,f,u₁⟩ := r
  refine ⟨Z,f.trans ?_,u₁⟩
  rw [Sensor.factor,div_eq_mul_inv,stepSize,← pow_mul,← pow_mul,mul_comm 5 d,inv_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

#print axioms start_control
#print axioms at_le
#print axioms advance
#print axioms SequenceRows.interval
#print axioms Controlled.smooth

end YMCS.Marked.XJ.Match.Compatible.LocalLift
