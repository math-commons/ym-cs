import StationaryDecay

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

variable {m K α : ℝ} (d : Decay m K α) (u : LocalForce B W m K)
open Real


def cornerCount (l : ℕ+) (u : ℝ) := RootCount.price 1 (u*(1/l.val)) 0

lemma corner_count {u : ℝ} (h : 0 < u) (j : Free l M) :
    ∑ x, exp (-u * dist (anchor l M j) (corner l M x)) ≤ cornerCount l u := by
  let f (x : Site M) := ((0:Fin 1),YMCS.Ward.Path.offset j.val.1 (start l x))
  have t : Function.Injective f := by
    intro x y e
    exact source_inj l M (WilsonFree.offset_inj _ (Prod.mk.inj e).2)
  let d (x : Site M) := dist (locate j.val.1) (locate (start l x))
  have b := RootCount.shells (μ := u*(1/l.val)) (c := 0) (by positivity) d f t (by
    intro x i
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) b
  apply sum_congr rfl
  intro x _
  rw [anchor,corner,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

def stationaryPrice (l : ℕ+) (τ m K α : ℝ) :=
  cornerCount l (α/2) * (3 * (3 * responseCost l τ m K α))

def derivativeRow (D : Space M →L[ℝ] Space2 l M) (r : ℝ) (j : Free l M) :=
  ∑ x, ∑ i, ∑ c, exp (r * dist (anchor l M j) (corner l M x)) * ‖D (probe x i c) j‖

include d u ht in
theorem stationary_rows (a : Reach (anchor l M) W.op 26) (j : Free l M) :
    derivativeRow (response B) (α/2) j ≤ stationaryPrice l τ m K α := by
  have p := half_pos d.e
  have q : 0 ≤ responseCost l τ m K α := by unfold responseCost; positivity
  rw [stationaryPrice]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (corner_count p j) (by positivity))
  rw [sum_mul,derivativeRow]
  apply sum_le_sum
  intro x _
  let y := dist (anchor l M j) (corner l M x)
  have h (i c : Axis) : exp (α/2 * y) * ‖response B (probe x i c) j‖ ≤
      exp (-(α/2) * y) * responseCost l τ m K α := by
    rw [show α/2 * y = -(α/2)*y + α*y by ring,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_column B ht W d u a x _ (probe_focus x i c)
      (unit_probe x i c).le j) (exp_pos _).le
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun c _ => h i c))
  refine e.trans_eq ?_
  simp [Axis]
  unfold y
  ring


end
end YMCS.Torus.Vacuum.Slice
