import CompactTests

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

lemma norm_free (x : Space2 l M) : angular (vel (fill x)) = ‖x‖^2 := by
  let g (e : Edge l M) (a : Axis) := (fill x e a)^2
  have sz (a : Axis) : Schur.links (components (vel (fill x)) a) =
      ∑ e : Edge l M, g e a := by
    rw [Schur.links,Fintype.sum_prod_type,sum_comm]
    simp only [components,vel,color_algebra,Complex.normSq_ofReal,g,pow_two]
  simp_rw [angular,sz]
  rw [sum_comm,← Fintype.sum_subtype_add_sum_subtype (marked l M) (fun e => ∑ a, g e a)]
  have hz : ∑ e : Fixed l M, ∑ a, g e.val a = 0 := sum_eq_zero fun e _ => by
    simp [g,fill,e.property]
  rw [hz,zero_add,PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun e _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun a _ => by
    simp [g,fill,e.property,Real.norm_eq_abs]

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}


theorem regular_test (r : Regular A) : ContDiffAt ℝ ω (testCost l M β τ A) 0 := by
  have f : ContDiffAt ℝ ω (fun p : Space M × Space2 l M => fill p.2) 0 :=
    (regular_fill _).comp _ contDiffAt_snd
  exact analytic_charge (at_lift f) raw_zero (at_lift contDiffAt_fst) β τ r

lemma test_zero (a : A 1 = 0) : testCost l M β τ A 0 = 0 := by
  change charge l M β τ A (lift 0) (rawPoint 0) = _
  rw [lift_zero,raw_zero,charge_one,a]

theorem lower_test (r : Tower (fine l M) β C A) (o : Schur.Orbit τ (fine l M) β C)
    (ht : 0 < τ) (x : Space2 l M) (ne : x ≠ 0) : ∃ Q : ℝ, 0 < Q ∧
    Tendsto (fun t : ℝ => 2*(testCost l M β τ A (0,t • x) - testCost l M β τ A 0)/t^2)
      (𝓝[≠] 0) (𝓝 Q) := by
  obtain ⟨c,K,hc,_,comp⟩ := compact_free l ht
  have jet := filled_jet (g := fun t : ℝ => t • x) (zero_smul _ x)
    (show HasDerivAt (fun t : ℝ => t • x) x 0 by simpa using (hasDerivAt_id' (0:ℝ)).smul_const x)
  obtain ⟨Q,d,p,_⟩ := comp M β C o A r _ _ jet (Eventually.of_forall fun _ => raw_tree_point _)
  rw [norm_free] at p
  have hb := (Schur.history (tower_properties r).1).1
  refine ⟨Q,lt_of_lt_of_le (mul_pos hc (mul_pos hb (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)))) p,?_⟩
  rw [test_zero (β := β) (τ := τ) (tower_properties r).2.2.1]
  simpa only [testCost,lift_zero,sub_zero] using d

end
end YMCS.Torus.Vacuum.Slice
