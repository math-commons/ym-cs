import TrueDerivative

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))


include old in
theorem normalized_vacuum (X : Space2 l M) :
    inner ℝ (W.op X) X = (l.val/β) * vacuumQ l M β τ C 0 X := by
  obtain ⟨_,r,_,_⟩ := data old
  obtain ⟨u,_,e,d⟩ := tower_properties r
  have hb := (Schur.history u).1
  have f := (joint_limit d τ (displaced_jet X) (const_jet M)).const_mul (l.val/β)
  apply tendsto_nhds_unique (W.second X) (f.congr' _)
  apply Eventually.of_forall
  intro t
  simp only [as_charge hb,show (0:Space2 l M).ofLp = 0 from rfl,still,charge_one,e]
  ring

include old ht in
theorem response_energy (v : Space M) :
    inner ℝ (W.op (response B v)) (response B v) ≤ 4 * angular (vel v) / τ := by
  obtain ⟨_,r,_,_⟩ := data old
  have h := (tower_properties r).1
  have p := (Schur.history h).1
  have z := normalized_vacuum old W 0
  rw [map_zero,inner_zero_left,vacuumQ,vel_fill_zero] at z
  have y := (mul_eq_zero.mp z.symm).resolve_left (by positivity : (l.val:ℝ)/β ≠ 0)
  have e := actual_minimum B old ht v 0
  rw [vacuumQ,vacuumQ,vel_fill_zero,joint_start,y,zero_add] at e
  rw [normalized_vacuum old W,vacuumQ]
  have a := joint_bound ht h (vel v) (vel (fill (response B v)))
  refine (mul_le_mul_of_nonneg_left (a.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left e _) (by norm_num)))
    (by positivity : 0 ≤ (l.val:ℝ)/β)).trans_eq ?_
  field_simp
  ring

include old ht in
theorem response_norm {m K : ℝ} (w : Controls m K W) (v : Space M) :
    m * ‖response B v‖^2 ≤ 4 * angular (vel v) / τ :=
  (w _).1.trans (response_energy B old ht W v)


end
end YMCS.Torus.Vacuum.Slice
