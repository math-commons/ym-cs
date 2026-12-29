import ObservedCost

/-!
# Matching the retained and unrestricted laws

These bounds keep the actual forward history with its prescribed block
size and noise parameter. A Run alone does not specify either one.
-/

set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}



variable {I I' : Laws M}

/-- Comparison on the physical stopping box, before dividing out its
unknown zero-field normalization. -/
lemma cap_pointwise (h : ReadAt p γ D M F n I) (h' : ReadAt p γ D M F j I')
    (u : Anchor p I (anchoredLog p I)) (u' : Anchor p I' (anchoredLog p I'))
    (g : SectionOn p M)
    (e : ∀ v, ‖anchoredLog p I' v - anchoredLog p I v‖ ≤ x) (q : x ≤ 1) (a : Field M) :
    ‖(I.inner p.r₀).a a - I.a 1 / I'.a 1 * (I'.inner p.r₀).a a‖ ≤
      2*x*‖(I.inner p.r₀).a a‖ := by
  by_cases v : Forest.flat p.r₀ a
  · obtain ⟨b,f,d⟩ := g.has v
    have r : (I.inner p.r₀).a a = I.a 1 * Complex.exp (anchoredLog p I b) := by
      simp only [Laws.inner,Set.indicator_of_mem (show a ∈ Laws.flatSet M p.r₀ from v)]
      rw [← (show I.a (expPoint p.t b.val) = I.a 1 * Complex.exp (anchoredLog p I b)
        from u.2.2.2 b),d]
      obtain ⟨_,v⟩ := h
      exact (v.laws.1.a.inv f a).symm
    have r' : (I'.inner p.r₀).a a = I'.a 1 * Complex.exp (anchoredLog p I' b) := by
      simp only [Laws.inner,Set.indicator_of_mem (show a ∈ Laws.flatSet M p.r₀ from v)]
      rw [← (show I'.a (expPoint p.t b.val) = I'.a 1 * Complex.exp (anchoredLog p I' b)
        from u'.2.2.2 b),d]
      obtain ⟨_,v⟩ := h'
      exact (v.laws.1.a.inv f a).symm
    rw [r,r',← mul_assoc,div_mul_cancel₀ _ u'.2.2.1,← mul_sub,norm_mul,norm_mul,
      norm_sub_rev,mul_left_comm (2*x)]
    exact mul_le_mul_of_nonneg_left (close_exp (e b) q) (norm_nonneg _)
  · have a₀ : a ∉ Laws.flatSet M p.r₀ := v
    simp only [Laws.inner,Set.indicator_of_notMem a₀,mul_zero,sub_zero,norm_zero,le_refl]

lemma cap_distance (h : ReadAt p γ D M F n I) (h' : ReadAt p γ D M F j I')
    (u : Anchor p I (anchoredLog p I)) (u' : Anchor p I' (anchoredLog p I'))
    (g : SectionOn p M)
    (e : ∀ v, ‖anchoredLog p I' v - anchoredLog p I v‖ ≤ x) (q : x ≤ 1) :
    ‖asDensity (I.inner p.r₀) - (I.a 1 / I'.a 1) • asDensity (I'.inner p.r₀)‖ ≤
      2*x*(I.inner p.r₀).mass := by
  rw [← scaled_density,← sub_density,density_mass,Laws.mass,Laws.mass,← integral_const_mul]
  exact integral_mono (Laws.ia _).norm ((I.inner p.r₀).ia.norm.const_mul _)
    (cap_pointwise h h' u u' g e q)

lemma cap_logs (w : ComplexWindow p γ D σ T₀)
    (t : T₀ ≤ a*F) (y : F ≤ exp (σ*(a*F)/2))
    (m : SideFloor a F M) (h : ReadAt p γ D M F n I) (h' : ReadAt p γ D M F j I')
    {Y Y' : Laws N} (s : Rect M N) (v : ReadAt p γ D N F n Y)
    (v' : ReadAt p γ D N F j Y')
    (e : ∀ u, ‖perLog p Y' u - perLog p Y u‖ ≤ 2*exp (-(σ*(a*F)))) :
    ∀ u, ‖anchoredLog p I' u - anchoredLog p I u‖ ≤ 3/2*localCost M (σ*a) F := by
  intro u
  have b : SideFloor 1 (a*F) M := by simpa [SideFloor] using m
  have d := w _ t _ y s b _ h v u
  have d' := w _ t _ y s b _ h' v' u
  have p₁ := norm_sub_le_norm_sub_add_norm_sub (perLog p I' u) (perLog p Y' (pulledBox s u))
    (perLog p I u)
  have p₂ := norm_sub_le_norm_sub_add_norm_sub (perLog p Y' (pulledBox s u))
    (perLog p Y (pulledBox s u)) (perLog p I u)
  rw [norm_sub_rev] at d
  rw [← per_total,← per_total,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Forest.count_pos _),localCost,mul_assoc σ]
  have b₁ : ‖perLog p I' u - perLog p I u‖ ≤ 3*(2*exp (-(σ*(a*F)))) := by
    linarith only [d,d',e (pulledBox s u),p₁,p₂]
  linarith only [mul_le_mul_of_nonneg_left b₁ (Forest.count_pos M).le]

set_option maxHeartbeats 720000 in
lemma Restored.observed_cap (ht : 0 < τ) (f : p.B ≤ F)
    (out : ∀ {N} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      Run W I J → W.good → W.positive →
      (Forest.exterior M p.r₀).rare W I (d*F))
    (u : Restored p (p.dataAt γ D) M F n A C d)
    (saved : exp (-(d/8*F)) ≤ exp (-(8*x)))
    (due : p.base+A*(Forest.count M/F^3)+C*(Forest.count M/F^3)*F ≤ x) :
    ∃ J, ReadAt p γ D M F n J ∧ CapBudget (observed l τ k n F M) (J.inner p.r₀) x := by
  obtain ⟨z,v,I,J,T,plan,m₁,e,i,j,_,_,_,live,zq,bal,tr,err,pay,_,_,sm,at₀,ad,_,rare⟩ := u
  subst M F
  have pos := zero_lt_one.trans_le (p.large.trans f)
  have read : ReadAt p γ D (z n).grid (z n).coupling n J :=
    ⟨(z n).action,path_of_prefix zq bal le_rfl plan⟩
  have r : Run (original z k) I J := live.1.run
  have o := rare _ (out (plan.chain ht ad) r (Laws.initial _ _ _) (Laws.actual_positive ..))
  have h := (Torus.strict_trace (inputGrid l n (z n).grid)
    (by positivity : 0 ≤ (z n).coupling*l.val^n) k).2.le
  have w := div_le_div_of_nonneg_right (I.inner_diff J p.r₀) h
  rw [add_div] at w
  have nz := observed_mass l τ k n (z n).grid pos
  rw [← observed_identify (plan.chain ht ad)] at nz ⊢
  have price : ‖I.trace‖ = (Z (inputGrid l n (z n).grid) ((z n).coupling*l.val^n) k).re := by
    rw [tr]
    exact Bridge.Chart.signed_norm (by positivity : 0 ≤ (z n).coupling*l.val^n) k _
  refine ⟨J,read,norm_pos_iff.mp nz,?_,?_⟩
  · rw [price]
    exact (div_le_div_of_nonneg_right (J.inner_mass _) h).trans
      (pay.trans (exp_le_exp.mpr due))
  · rw [price,two_mul]
    exact (w.trans (add_le_add err o)).trans (add_le_add saved saved)

def ReturnControl (p : Setup l τ k) (γ D V d C : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F in atTop, ∀ M : Shape, WindowSize a V F M →
    ∀ (n : ℕ) (x : ℝ), exp (-(d/8*F)) ≤ exp (-(8*x)) →
    p.base+A*(Forest.count M/F^3)+C*(Forest.count M/F^3)*F ≤ x →
    ∃ J, ReadAt p γ D M F n J ∧ CapBudget (observed l τ k n F M) (J.inner p.r₀) x

lemma select_window (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') :
    ∃ σ T V d C, 0 < σ ∧ 0 < V ∧ 0 < d ∧
      ComplexWindow p γ D σ T ∧ ReturnControl p γ D V d C := by
  have ready : Equipped p γ D := q.2.1
  let m' : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨r,g,rg,_⟩ := ready.calibrate (m := m') hl ht budget
    (by unfold m'; simp) (by unfold m'; simp)
  obtain ⟨s,T,h,_,win⟩ := actual_window (by omega) ht budget
  obtain ⟨V,v,u⟩ := win.return_range h q (by omega) ht g rg
  have b : 0 < Forest.rejectionRate l r := by unfold Forest.rejectionRate; positivity
  obtain ⟨σ,T₀,hσ,log⟩ := log_window (by omega) ht budget
  refine ⟨σ,T₀,V,_,p.rate D',hσ,v,b,log,?_⟩
  intro a ha
  obtain ⟨A,u₁,u₂⟩ := u a ha
  refine ⟨A,u₁,?_⟩
  filter_upwards [u₂,rare_cap hl g V ha rg,eventually_ge_atTop p.B]
    with F z cap f
  exact fun M w n x saved due => (z M w n).observed_cap ht f (cap M w n) saved due

#print axioms cap_pointwise
#print axioms cap_distance
#print axioms cap_logs
#print axioms Restored.observed_cap
#print axioms select_window

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
