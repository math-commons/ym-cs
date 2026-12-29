import ResponseBound

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)


def corner (l : ℕ+) (M : Shape) (x : Site M) := scaledSite (M := M) l (start l x)
def focused (v : Space M) (x : Site M) := ∀ e, e.1 ≠ x → v e = 0

lemma focus_lift {x : Site M} {v : Space M} (a : focused v x) (t : ℝ)
    (e : Site M × Axis) (h : e.1 ≠ x) : lift (t • v) e = 1 := by
  have z := congrFun (lift_zero (M := M)) e
  rw [lift,Pi.smul_apply,a e h,smul_zero]
  exact z

lemma localized_cost {x : Site M} {v : Space M} (a : focused v x) (t : ℝ)
    {X Y : Space2 l M} (b : ∀ i, dist (anchor l M i) (corner l M x) ≤ 13 → X i = Y i) :
    charge l M β τ A (lift (t • v)) (displace l M 1 X.ofLp) -
      charge l M β τ A 1 (displace l M 1 X.ofLp) =
    charge l M β τ A (lift (t • v)) (displace l M 1 Y.ofLp) -
      charge l M β τ A 1 (displace l M 1 Y.ofLp) := by
  have h (i : Axis) := MeanSeries.predict_local (scaledSite (M := M) l) unit_step x
    (displace_eq (U := 1) b) i
  simp only [charge,add_sub_add_left_eq_sub,← mul_sub,distance,← sum_sub_distrib]
  apply congrArg (fun r : ℝ => β/l.val/τ * r)
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  by_cases d : y = x
  · subst y
    simp only [lag,h]
  · simp [lag,focus_lift a _ (y,i) d]

include old in
theorem localized_force {x : Site M} {v : Space M} (a : focused v x)
    {X Y : Space2 l M} (b : ∀ i, dist (anchor l M i) (corner l M x) ≤ 13 → X i = Y i) :
    vacuumQ l M β τ C (vel v) X - vacuumQ l M β τ C 0 X =
      vacuumQ l M β τ C (vel v) Y - vacuumQ l M β τ C 0 Y := by
  obtain ⟨_,r,_,_⟩ := data old
  have e := (tower_properties r).2.2.2
  have z := lift_jet (x := fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  have q (Z : Space2 l M) := (joint_limit e τ (displaced_jet Z) z).sub
    (joint_limit e τ (displaced_jet Z) (const_jet M))
  apply tendsto_nhds_unique (q X) ((q Y).congr' _)
  refine Eventually.of_forall fun t => ?_
  simp only [← sub_div,← mul_sub]
  have h : ∀ i, dist (anchor l M i) (corner l M x) ≤ 13 → (t • X) i = (t • Y) i :=
    fun i hi => by rw [PiLp.smul_apply,PiLp.smul_apply,b i hi]
  rw [localized_cost (A := A) a t h]


end
end YMCS.Torus.Vacuum.Slice
