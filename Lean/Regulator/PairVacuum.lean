import TwoEntries
/-! The zeroth coefficient of the two-link test is already controlled
uniformly by the orbit kernel. -/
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

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}

def polar (C : Schur.Cov N) (u v : Vars N) : ℝ :=
  ∑ k, ∑ e, ∑ f, VacuumDensity.scalar C e f * (u (f,k) * v (e,k))

def second (β : ℝ) (F : Field N → ℝ) (u v : Vars N) :=
  fderiv ℝ (fderiv ℝ (value β F)) 0 u v

lemma ray_form (old : Solved τ N β C F) (u : Vars N) (hu : Box u) :
    second β F u u = 2 * polar C u u := by
  obtain ⟨_,_,a⟩ := Jet.to_second _ (expansion old u) (correct _ _ hu old)
  rw [read_density _ _ hu,diag,Complex.ofReal_inj,iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_succ_apply_right] at a
  change second β F u u / (↑(Nat.factorial 2):ℝ) = polar C u u at a
  norm_num [Nat.factorial] at a
  linarith

lemma spike_form (C : Schur.Cov N) (e c : AngleSlot N) :
    polar C (unit c) (unit e) =
      if c.2 = e.2 then VacuumDensity.scalar C e.1 c.1 else 0 := by
  obtain ⟨e,i⟩ := e
  obtain ⟨c,j⟩ := c
  simp [polar,unit,Pi.single_apply,ite_and,mul_ite,eq_comm]

lemma add_form (C : Schur.Cov N) (v w : Vars N) :
    polar C (v+w) (v+w) =
      polar C v v + polar C w w + (polar C v w + polar C w v) := by
  simp only [polar,← sum_add_distrib,Pi.add_apply]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma spike_box (e : AngleSlot N) : Box (unit e) := by
  intro i
  simp only [unit,Pi.single_apply]; split <;> simp

lemma second_form (old : Solved τ N β C F) (e c : AngleSlot N) :
    second β F (unit c) (unit e) = polar C (unit c) (unit e) + polar C (unit e) (unit c) := by
  by_cases ne : e = c
  · subst c; rw [ray_form old _ (spike_box e),two_mul]
  have h : Box (unit c + unit e) := by
    intro i
    by_cases k : i = c
    · subst i; simp [unit,Pi.single_eq_of_ne (Ne.symm ne)]
    · simpa [unit,Pi.single_eq_of_ne k] using spike_box e i
  have s := ray_form old _ h
  rw [add_form] at s
  have eq : second β F (unit e) (unit c) = second β F (unit c) (unit e) :=
    (analytic old).isSymmSndFDerivAt (by simp) _ _
  have b : second β F (unit c + unit e) (unit c + unit e) =
      second β F (unit c) (unit c) + second β F (unit c) (unit e) +
      (second β F (unit e) (unit c) + second β F (unit e) (unit e)) := by
    simp [second]
  rw [b,eq,ray_form old _ (spike_box c),ray_form old _ (spike_box e)] at s
  linarith

lemma entry_zero (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (e c : AngleSlot M) :
    entry B e c 0 = second (β/l.val) B.output (unit c) (unit e) := by
  let f := value (β/l.val) B.output
  let L := ContinuousLinearMap.apply ℝ ℝ (unit e)
  have d : DifferentiableAt ℝ (fderiv ℝ f) 0 := (analytic ok).analyticAt.fderiv.differentiableAt
  have g := (L.hasFDerivAt.comp 0 d.hasFDerivAt).congr_of_eventuallyEq (envelope B hb ok e).symm
  rw [entry,g.fderiv]; rfl

lemma span_distance (e c : AngleSlot N) :
    (span c e : ℝ) ≤ dist (locate e.1.1) (locate c.1.1) := by
  obtain ⟨d,_,a⟩ := exists_mem_eq_sup (univ : Finset Axis) ⟨0,mem_univ _⟩
    (fun d => (Ward.Path.offset c.1.1 e.1.1 d).natAbs)
  rw [span,a]
  exact (actualGrid N).axis _ _ _

theorem vacuum_pair (ht : 0 < τ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ {N : Shape} {β : ℝ} {C : Schur.Cov N} {F : Field N → ℝ},
      Solved τ N β C F → ∀ (e c : AngleSlot N),
      |second β F (unit c) (unit e)| ≤ K * Real.exp (-δ * span c e) := by
  obtain ⟨δ,K,d,k,g⟩ := spatial_kernel ht
  refine ⟨δ,K,d,k,?_⟩
  intro N β C F ok e c
  have q := g (data ok).1
  have half (e c : AngleSlot N) :
      |polar C (unit c) (unit e)| ≤ K * Real.exp (-δ * dist (locate e.1.1) (locate c.1.1)) / 2 := by
    rw [spike_form]
    split
    · rw [VacuumDensity.scalar,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),dist_comm]
      exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (q _ _ _ _)) (by norm_num)
    rw [abs_zero]; positivity
  rw [second_form ok]
  have b := half c e
  rw [dist_comm] at b
  refine (abs_add_le _ _).trans ((add_le_add (half e c) b).trans ?_)
  rw [add_halves]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (span_distance e c) (by linarith))) k.le

theorem uniform_zero (ht : 0 < τ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {l : ℕ+} {M : Shape} {β : ℝ} {D : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ}, 0 < β → ∀ B : Branch l M β τ A,
      Solved τ M (β/l.val) (Schur.step l M τ D) B.output → ∀ e c : AngleSlot M,
      |entry B e c 0| ≤ K * Real.exp (-δ * span c e) := by
  obtain ⟨δ,K,d,k,g⟩ := vacuum_pair ht
  refine ⟨δ,K,d,k,?_⟩
  intro l M β D A hb B ok e c
  rw [entry_zero B hb ok]
  exact g ok e c

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
