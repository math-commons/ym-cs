import ComplexAbsolute
/-!
A second difference annihilates every monomial missing either distinguished slot.
Repeated physical letters are allowed. The residual exponent pays for the sum
over all possible anchors even on a torus with very small periods.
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

open Hol Real
variable {p : ℕ} {r y : ℝ}
abbrev Config (N : Shape) := AngleSlot N → ℂ

def input (y : ℝ) (b : ListOf N p) (s : Finset (Fin p)) (z : Fin p → ℂ) : Config N :=
  fun a => ∑ j ∈ s, z j * (if b j = a then (↑y : ℂ)⁻¹ else 0)

lemma close (hy : 0 < y) (b : ListOf N p) (s : Finset (Fin p))
    {z : Fin p → ℂ} (hz : ‖z‖ < y/(p+1:ℝ)) :
    ‖input y b s z‖ < 1 := by
  apply (pi_norm_lt_iff one_pos).mpr
  intro a
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ _ ∈ s, y/(p+1:ℝ)*y⁻¹ := by
      apply sum_le_sum; intro j _
      rw [norm_mul]
      apply mul_le_mul ((norm_le_pi_norm z j).trans hz.le) _ (norm_nonneg _) (by positivity)
      split
      · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
      · rw [norm_zero]; positivity
    _ ≤ ∑ _ : Fin p, y/(p+1:ℝ)*y⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ < 1 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      linarith

lemma input_analytic (y : ℝ) (b : ListOf N p) (s : Finset (Fin p)) (z : Fin p → ℂ) :
    AnalyticAt ℂ (input y b s) z := by
  apply ContDiffAt.analyticAt
  unfold input
  exact contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun _ _ =>
    (contDiffAt_apply _ _ _ _).mul contDiffAt_const

lemma absent (T : OutputSeries N) (m : AngleSlot N →₀ ℕ)
    (y : ℝ) (b : ListOf N p) (s : Finset (Fin p)) (z : Fin p → ℂ) (i : Fin p)
    (h : b i ∉ m.support) :
    mon T m (input y b (s.erase i) z) = mon T m (input y b s z) := by
  refine congrArg (entry m T * ·) (prod_congr rfl ?_)
  intro u hu
  have a : b i ≠ u.1 := by
    have k := (mem_sigma.mp (show u ∈ m.support.sigma _ from hu)).1
    exact fun e => h (e.symm ▸ k)
  apply sum_subset (erase_subset i s)
  intro j hj ne
  have eji : j = i := by
    by_contra k; exact ne (mem_erase.mpr ⟨k,hj⟩)
  simp [eji,a]

def rect (y : ℝ) (b : ListOf N p) (i j : Fin p) (z : Fin p → ℂ) (f : Config N → ℂ) :=
  f (input y b univ z) - f (input y b (univ.erase i) z) -
    f (input y b (univ.erase j) z) + f (input y b ((univ.erase i).erase j) z)

lemma active (T : OutputSeries N) (m : AngleSlot N →₀ ℕ)
    (y : ℝ) (b : ListOf N p) (z : Fin p → ℂ) (i j : Fin p)
    (h : rect y b i j z (mon T m) ≠ 0) : b i ∈ m.support ∧ b j ∈ m.support := by
  unfold rect at h
  constructor
  · by_contra e; apply h
    rw [erase_right_comm,absent T m _ _ _ _ i e,absent T m _ _ _ _ i e]
    ring
  · by_contra e; apply h
    rw [absent T m _ _ _ _ j e,absent T m _ _ _ _ j e]
    ring

lemma reach (m : AngleSlot N →₀ ℕ) (x : Site N) (b : ListOf N p) (i j : Fin p)
    (a : b i ∈ m.support) (c : b j ∈ m.support) :
    (gap b i j : ℝ) + dist (locate x) (fineMark N (b i)) ≤
      2 * Metric.diam ({locate x} ∪ fineMark N '' (m.support : Set _)) := by
  let U := ({locate x} : Set _) ∪ fineMark N '' (m.support : Set _)
  have inside : fineMark N (b i) ∈ U := Or.inr ⟨_,a,rfl⟩
  have second : fineMark N (b j) ∈ U := Or.inr ⟨_,c,rfl⟩
  have near : locate x ∈ U := Or.inl rfl
  have bd := (Set.toFinite U).isBounded
  have g : (gap b i j : ℝ) ≤ dist (fineMark N (b j)) (fineMark N (b i)) := by
    have ne : (univ : Finset Axis).Nonempty := ⟨0,mem_univ _⟩
    obtain ⟨d,_,e⟩ := exists_mem_eq_sup univ ne
      (fun d => (Ward.Path.offset (b i).1.1 (b j).1.1 d).natAbs)
    rw [gap,e]
    exact (actualGrid N).axis _ _ _
  rw [two_mul]
  exact add_le_add (g.trans (Metric.dist_le_diam_of_mem bd second inside))
    (Metric.dist_le_diam_of_mem bd near inside)
variable (hr : 0 < r) (hy : 0 < y) (T : OutputSeries N) (x : Site N)
    (b : ListOf N p) (i j : Fin p) {z : Fin p → ℂ} (hz : ‖z‖ < y/(p+1:ℝ))

include hr hy hz in
lemma local_bound (m : AngleSlot N →₀ ℕ) :
    ‖rect y b i j z (mon T m)‖ ≤
      (4 * exp (-(r/2) * gap b i j) * point x (r/2) (b i)) *
      ((w (fineMark N) hr.le {locate x}).val m * ‖entry m T‖) := by
  by_cases q : rect y b i j z (mon T m) = 0
  · rw [q,norm_zero]
    exact mul_nonneg (by unfold point; positivity)
      (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  obtain ⟨a,c⟩ := active T m y b z i j q
  have one (s : Finset (Fin p)) : ‖mon T m (input y b s z)‖ ≤ ‖entry m T‖ :=
    mon_le T m fun k => (norm_le_pi_norm _ k).trans (close hy b s hz).le
  have total : ‖rect y b i j z (mon T m)‖ ≤ 4 * ‖entry m T‖ := by
    unfold rect
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (one _) (one _))) (one _))) (one _)).trans_eq ?_)
    ring
  refine total.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [point,w,mul_assoc,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (reach m x b i j a c) hr.le
  exact le_mul_of_one_le_right (by norm_num) (one_le_exp (by linarith only [h]))

include hr hy hz in
theorem site_bound :
    ‖rect y b i j z (Hol.eval T)‖ ≤
      (4 * exp (-(r/2) * gap b i j) * point x (r/2) (b i)) *
        cost (w (fineMark N) hr.le {locate x}) T := by
  have series' (s : Finset (Fin p)) :
      HasSum (fun m => mon T m (input y b s z)) (Hol.eval T (input y b s z)) :=
    (Hol.series _ (fun k => (norm_le_pi_norm _ k).trans (close hy b s hz).le)).hasSum
  have S : HasSum (fun m => rect y b i j z (mon T m)) (rect y b i j z (Hol.eval T)) :=
    (((series' _).sub (series' _)).sub (series' _)).add (series' _)
  rw [← S.tsum_eq]
  exact tsum_of_norm_bounded ((SpatialCost.converges _ _).hasSum.mul_left _)
    (local_bound hr hy T x b i j hz)

include hr hy hz in
theorem aggregate {K : ℝ} (hk : 0 ≤ K) {G : Dens N} (h : pays hr.le K G) :
    ‖∑ x, rect y b i j z (Hol.eval (G x))‖ ≤
      4 * volume (r/2) * K * exp (-(r/2) * gap b i j) := by
  let a := 4 * exp (-(r/2) * gap b i j)
  have e : ∑ x, point x (r/2) (b i) ≤ volume (r/2) := by
    let f (x : Site N) : AngleSlot N := ((x,0),0)
    have sub : Function.Injective f := fun _ _ h => congrArg (fun y : AngleSlot N => y.1.1) h
    calc
      _ = ∑ x, point (b i).1.1 (r/2) (f x) :=
        sum_congr rfl fun _ _ => by unfold point fineMark f; rw [dist_comm]
      _ = ∑ j ∈ univ.image f, point (b i).1.1 (r/2) j := (sum_image sub.injOn).symm
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)).trans
        (single (half_pos hr) _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, a * point x (r/2) (b i) * K :=
      sum_le_sum fun x _ => (site_bound hr hy _ x b i j hz).trans
        (mul_le_mul_of_nonneg_left (h x) (by unfold point; positivity))
    _ = a * (∑ x, point x (r/2) (b i)) * K := by rw [← sum_mul,← mul_sum]
    _ ≤ a * volume (r/2) * K := by gcongr
    _ = _ := by unfold a; ring

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
