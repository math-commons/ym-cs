import HistoryInteraction
/-!
Only one coarse mismatch survives a derivative of the reduced action.
We freeze the actual selected minimizer when taking this derivative.
No representative is assumed to be minimizing outside the real germ.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}
open Germ
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)

def perturb (u : Vars M) (e : AngleSlot M) (t : ℝ) :=
  lift (assemble M (u + t • unit e))

def penaltyLink (u : Vars M) (e : AngleSlot M) (Q : SU) (t : ℝ) :=
  defect (perturb u e t e.1 * Q⁻¹)

def observed (e : AngleSlot M) (u : Vars M) : SU :=
  Vacuum.predict l M (B.center (lift (assemble M u))) e.1

def force (e : AngleSlot M) (u : Vars M) : ℝ :=
  τ⁻¹ * deriv (penaltyLink u e (observed B e u)) 0

lemma varying (u : Vars M) (e : AngleSlot M) (Q : SU) :
    DifferentiableAt ℝ (penaltyLink u e Q) 0 := by
  have a : ContDiffAt ℝ ω (fun t : ℝ => assemble M (u + t • unit e)) 0 := by fun_prop
  have b : LinkAt (fun _ : ℝ => Q) 0 := fun _ _ => contDiffAt_const
  exact (((at_lift a e.1).mul b.rev).loss).differentiableAt (by simp)

lemma unchanged (u : Vars M) (e : AngleSlot M) (t : ℝ) (a : Site M × Axis) (h : a ≠ e.1) :
    perturb u e t a = perturb u e 0 a := by
  have eq : assemble M (u+t • unit e) a = assemble M (u+(0:ℝ) • unit e) a := by
    funext k
    change u (a,k) + t * unit e (a,k) = u (a,k) + 0 * unit e (a,k)
    rw [unit,Pi.single_eq_of_ne (show (a,k) ≠ e from fun q => h (congrArg Prod.fst q)),mul_zero,
      mul_zero]
  exact congrArg (fun v => curve v 1) eq

lemma increment (u : Vars M) (e : AngleSlot M) (U : Field (fine l M)) (t : ℝ) :
    distance l M U (perturb u e t) - distance l M U (perturb u e 0) =
      penaltyLink u e (Vacuum.predict l M U e.1) t - penaltyLink u e (Vacuum.predict l M U e.1) 0 := by
  rw [distance,distance,← sum_sub_distrib,sum_eq_single_of_mem e.1.2 (mem_univ _)]
  · rw [← sum_sub_distrib,sum_eq_single_of_mem e.1.1 (mem_univ _)]
    · rfl
    · intro y _ hy
      unfold lag
      rw [unchanged u e t _ (fun q => hy (congrArg Prod.fst q)),sub_self]
  · intro j _ hj
    apply sub_eq_zero.mpr
    exact sum_congr rfl fun _ _ => by
      unfold lag
      rw [unchanged u e t _ (fun q => hj (congrArg Prod.snd q))]

lemma fixed (hb : 0 < β) (u : Vars M) (e : AngleSlot M) :
    HasDerivAt (fun t => charge l M β τ A (perturb u e t)
      (B.center (lift (assemble M u))) / (β/l.val)) (force B e u) 0 := by
  let U := B.center (lift (assemble M u))
  let f := penaltyLink u e (observed B e u)
  have d : HasDerivAt (fun t => τ⁻¹ * f t) (force B e u) 0 :=
    ((varying _ _ _).hasDerivAt).const_mul _
  refine (d.add_const (charge l M β τ A (perturb u e 0) U / (β/l.val) - τ⁻¹ * f 0)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => ?_
  have k : distance l M U (perturb u e t) = distance l M U (perturb u e 0) +
      (f t - f 0) := by rw [add_comm]; exact sub_eq_iff_eq_add.mp (increment u e U t)
  change charge _ _ _ _ _ _ U / _ = _
  have p : 0 < (l.val:ℝ) := by positivity
  rw [charge,charge,k,add_div,add_div (A U),div_eq_mul_inv (β / _),mul_assoc (β / _),
    mul_div_cancel_left₀ _ (div_pos hb p).ne',mul_assoc (β / _),mul_div_cancel_left₀ _ (div_pos hb p).ne']
  ring

lemma envelope (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output) (e : AngleSlot M) :
    (fun u => fderiv ℝ (value (β/l.val) B.output) u (unit e)) =ᶠ[𝓝 0] force B e := by
  let f := value (β/l.val) B.output
  have a := ((assemble M).continuous.tendsto 0)
  rw [map_zero] at a
  have b := a.prodMk_nhds ((selected_limit B).comp a)
  filter_upwards [a.eventually (selected_point B),b.eventually (joint_test B).eventually_nhds,
    (analytic ok).eventually (by simp)] with u eq ne du
  let v := selected B (assemble M u)
  let U := B.center (lift (assemble M u))
  let g (t : ℝ) := charge l M β τ A (perturb u e t) U / (β/l.val)
  let w (t : ℝ) := u + t • unit e
  have wz : w 0 = u := by simp [w]
  have dw : HasDerivAt w (unit e) 0 := (ray_linear _).const_add _
  have k : IsLocalMin (fun t => g t - f (w t)) 0 := by
    have z : Tendsto (fun t => (assemble M (w t),v)) (𝓝 0) (𝓝 (assemble M u,v)) := by
      have h := ((assemble M).continuous.tendsto _).comp dw.continuousAt.tendsto
      rw [wz] at h
      exact h.prodMk_nhds tendsto_const_nhds
    have eq0 : g 0 = f (w 0) := by rw [wz]; simp [g,perturb,f,value,Branch.output,U]
    filter_upwards [z.eventually ne] with t ht
    rw [eq0,sub_self,sub_nonneg]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change B.output (lift (assemble M (w t))) ≤
      charge l M β τ A (lift (assemble M (w t))) (rawPoint (selected B (assemble M u))) at ht
    rwa [eq] at ht
  have df : HasFDerivAt f (fderiv ℝ f u) (w 0) := by
    rw [wz]; exact (du.differentiableAt (by simp)).hasFDerivAt
  exact (sub_eq_zero.mp (k.hasDerivAt_eq_zero ((fixed B hb u e).sub
    (df.comp_hasDerivAt 0 dw)))).symm

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
