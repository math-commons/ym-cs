import DirectBound

/-!
# Combining the scaled linear response with the true nonlinear error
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


def increase (p : Setup l τ k) (H : ℝ) :=
  (H + rateFee p H) + moveFactor p * (1 + H + rateFee p H)

lemma increase_nn (p : Setup l τ k) (h : 0 ≤ H) : 0 ≤ increase p H := by
  have m := move_pos p
  have v := rateFee_nonneg p h
  unfold increase
  positivity

lemma arithmetic_step {a R S : ℝ} (e : Allow p q H G) (c : 0 ≤ C) (b : 0 < a)
    (y : a^i * R ≤ (1+stepSize l i * H)*C)
    (u : a^i * S ≤ rateFee p H * (1/2:ℝ)^i*C) :
    a⁻¹ * (rateMove p i 3 * (R+S)) ≤
      ((1 + increase p H * (1/2:ℝ)^i)*C) / a^(i+1) := by
  let t : ℝ := (1/2:ℝ)^i
  have z : 0 ≤ t := by unfold t;positivity
  have j : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have k := e.paid
  have m := move_pos p
  have f := rateFee_nonneg p k
  have x : rateMove p i 3 ≤ 1 + t * moveFactor p :=
    (rate_split p i 3).trans (by unfold moveFactor;gcongr;exact e.step i)
  have r : a^i * (R+S) ≤ (1+t*(H+rateFee p H))*C := by
    rw [mul_add]
    refine (add_le_add y u).trans ?_
    have h := e.step i
    unfold t
    rw [show (1+(1/2:ℝ)^i*(H+rateFee p H))*C =
      (1+(1/2:ℝ)^i*H)*C+rateFee p H*(1/2:ℝ)^i*C by ring]
    gcongr
  rw [le_div_iff₀ (by positivity),pow_succ]
  calc
    _ = rateMove p i 3 * (a^i * (R+S)) := by field_simp
    _ ≤ (1+t*moveFactor p)*((1+t*(H+rateFee p H))*C) :=
      (mul_le_mul_of_nonneg_left r (rate_pos ..).le).trans
        (mul_le_mul_of_nonneg_right x (by positivity))
    _ = (1+(H+rateFee p H + moveFactor p * (1+t*(H+rateFee p H)))*t)*C := by ring
    _ ≤ (1+increase p H*t)*C := by
      unfold increase
      have g := mul_le_of_le_one_left (add_nonneg k f) j
      rw [add_assoc 1 H]
      gcongr

lemma step_eq (w : Steps p V B q d) (h : i < d)
    (o : Sensor (subGrid l N (i+1))) (r : Coefficients (subGrid l N i)) (U : Field N)
    (u : InPatch p U) :
    (o.factor l)⁻¹ • (r.read p (view p (V i) U) + beforeError p V B i o r U) =
      o.read p (view p (V (i+1)) U) := by
  simp only [beforeError,Function.comp_apply,stepError,add_sub_cancel,
    inv_smul_smul₀ (o.positive l).ne',view,w.traj i h U u]

def nextLimit (p : Setup l τ k) (H C : ℝ) (i : ℕ) :=
  (1 + increase p H * (1/2:ℝ)^i)*C

theorem Controlled.next (a : Controlled p V i C) (c : 1 ≤ C)
    (s : SingleChart p.t) (t : Narrow l p.t) (g : Continuation.Gate p.t)
    (e : Allow p q H G) (w : Steps p V B q d)
    (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i))
    (h : i < d) (k : ∀ o, ∃ r, TransferRow p B i o H r) :
    Controlled p V (i+1) (nextLimit p H C i) := by
  intro o
  obtain ⟨r,v⟩ := k o
  obtain ⟨R,y,j⟩ := v.error s t g e w b h c a
  have z := (a.pay _ r).add y
  have m := (PaysAt.next (z:=o.base) z).real (inv_pos.mpr (o.positive l)).le
  exact (m.same (step_eq w h o r)).inc (arithmetic_step e (zero_le_one.trans c)
    (o.positive l) (v.charge (zero_le_one.trans c)) j)

#print axioms increase_nn
#print axioms arithmetic_step
#print axioms step_eq
#print axioms Controlled.next

end YMCS.Marked.XJ.Match.Compatible.LocalLift
