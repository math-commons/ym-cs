import DepthLift

/-! Continuous dependence of the tree minimizer on the fine covariance.
Continuity is needed only at a fixed positive family on a fixed grid. -/
set_option autoImplicit false
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {τ β : ℝ}

section
variable {X Y I J : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype J]

lemma path_limit {u : ℕ → TreeQuotient.Field X I} {v : TreeQuotient.Field X I}
    (z : Tendsto u atTop (𝓝 v)) (d : I → X) (x : X) (w : Word I) :
    Tendsto (fun n => path d (u n) x w) atTop (𝓝 (path d v x w)) := by
  induction w generalizing x with
  | nil => simpa only [path] using (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ)))
  | cons a w ih =>
    simp only [path]
    apply Filter.Tendsto.add _ (ih _)
    have h (y : X) (i : I) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z y) i
    rcases a with ⟨i,b⟩
    cases b
    · simpa only [edge,Bool.false_eq_true,if_false] using h x i
    · simpa only [edge,if_true] using (h (x-d i) i).neg

lemma tree_limit (G : Grid X Y I J)
    {u : ℕ → TreeQuotient.Field X I} {v : TreeQuotient.Field X I}
    {ψ : ℕ → Y → ℂ} {φ : Y → ℂ} (z : Tendsto u atTop (𝓝 v))
    (p : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun n => fitTree G (u n) (ψ n)) atTop (𝓝 (fitTree G v φ)) := by
  have leg (y : Y) : Tendsto (fun n => G.leg (u n) y) atTop (𝓝 (G.leg v y)) := by
    unfold Grid.leg
    exact tendsto_finsetSum _ fun _ _ => (path_limit z _ _ _).const_mul _
  have c (x : X) : Tendsto (fun n => G.correct (u n) (ψ n+G.leg (u n)) x)
      atTop (𝓝 (G.correct v (φ+G.leg v) x)) :=
    ((tendsto_pi_nhds.mp p _).add (leg _)).sub (path_limit z _ _ _)
  apply z.add
  exact tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun i => (c _).sub (c _)

end

lemma inverse_limit {u : ℕ → Data M} {v : Data M} (z : Tendsto u atTop (𝓝 v)) (β : ℝ) :
    Tendsto (fun n => inverse β (u n)) atTop (𝓝 (inverse β v)) := by
  unfold inverse
  refine tendsto_finsetSum _ fun p _ => ?_
  exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun i =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z p) i).div_const _).const_mul _

section
variable {C : ℕ → Cov M} {D : Cov M}

lemma h_limit (z : Tendsto C atTop (𝓝 D)) (p : Positive D) (q : Mode M) (i : Axis) :
    Tendsto (fun n => h (C n) q i) atTop (𝓝 (h D q i)) :=
  (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z q) i).inv₀ (p q i).ne'

lemma shift_limit (z : Tendsto C atTop (𝓝 D)) (p : Positive D) (a : Data M) (q : Mode M) :
    Tendsto (fun n => shift (C n) a q) atTop (𝓝 (shift D a q)) := by
  by_cases eq : q = 0
  · simp only [shift,eq,if_true]
    exact tendsto_const_nhds
  simp only [shift,if_neg eq,adjust]
  apply Filter.Tendsto.div _ _ (Complex.ofReal_ne_zero.mpr (denom p eq).ne')
  · exact tendsto_finsetSum _ fun i _ =>
      (((Complex.continuous_ofReal.tendsto _).comp (h_limit z p q i)).mul_const _).mul_const _
  exact (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => (h_limit z p q i).mul_const _)

lemma current_limit (z : Tendsto C atTop (𝓝 D)) (p : Positive D) (a : Data M) :
    Tendsto (fun n => current (C n) a) atTop (𝓝 (current D a)) := by
  refine tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun i => ?_
  by_cases eq : q = 0
  · simp only [current,eq,if_true]
    exact tendsto_const_nhds
  have s := shift_limit z p a q
  simp only [shift,current,if_neg eq,force] at s ⊢
  exact ((Complex.continuous_ofReal.tendsto _).comp (h_limit z p q i)).mul
    (tendsto_const_nhds.sub (s.mul_const _))

end

lemma iter_limit (hl : 2 ≤ l.val) (τ : ℝ) (M : Shape) :
    Tendsto (fun n => iter l τ n M) atTop (𝓝 (limit l τ M)) :=
  tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun i => to_limit hl τ q i

theorem lift_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (β : ℝ) (a : Data M) :
    Tendsto (fun n => liftAt l β τ (iter l τ n (fine l M)) a)
      atTop (𝓝 (liftAt l β τ (limit l τ (fine l M)) a)) := by
  have p : Positive (limit l τ M) := fun q i => ht.trans_le (limit_above hl ht q i)
  have z := (iter_limit hl τ M).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,iter] at z
  rw [limit_step hl τ M] at p z
  have u := current_limit z p a
  apply tree_limit
  · apply inverse_limit
    refine tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun i => ?_
    by_cases eq : q = 0
    · simp only [representative,eq,if_true]
      exact tendsto_const_nhds
    simp only [representative,if_neg eq,pull]
    exact ((Complex.continuous_ofReal.tendsto _).comp (to_limit hl τ q i)).mul
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u _) i).const_mul _)
  refine tendsto_pi_nhds.mpr fun x => ?_
  have y := inverse_limit (M := M) (u := fun n q _ => shift (step l M τ
      (iter l τ n (fine l M))) a q)
    (v := fun q _ => shift (step l M τ (limit l τ (fine l M))) a q)
    (tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun _ => shift_limit z p a q) (β/l.val)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp y x) 0

end
end YMCS.Torus.Schur.Depth
