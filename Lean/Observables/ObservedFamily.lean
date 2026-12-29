import ObservedLimit

/-!
# The limiting family of normalized signed link laws
-/

set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Cells Comparison Real

variable {M N : Shape} {l : ℕ+} {k : ℤ} {n j : ℕ} {F τ a V : ℝ}

def ObservationWindow (a V : ℝ) (M : Shape) :=
  {F : ℝ | 0 < F ∧ WindowSize a (V*fraction a) F M}

def observedLimit (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (F : ℝ) :=
  limUnder atTop (fun n => observedDensity l τ k n F M)

lemma ObservationWindow.bounds (ha : 0 < a) (hv : 0 < V)
    (s : F ∈ ObservationWindow a V M) :
    min 1 ((V*fraction a)⁻¹) ≤ F ∧ F ≤ ((M 0).val:ℝ)/a := by
  refine ⟨?_,(le_div_iff₀ ha).mpr (by rw [mul_comm]; exact s.2.1 0)⟩
  by_cases h : 1 ≤ F
  · exact min_le_of_left_le h
  have x := (Forest.count_ge _).trans s.2.2
  have v := mul_pos hv (fraction_pos ha)
  have y : F^3 ≤ F := by
    have z := pow_le_pow_of_le_one s.1.le (le_of_not_ge h) (show 1 ≤ 3 by decide)
    simpa using z
  exact min_le_of_right_le ((inv_le_iff_one_le_mul₀ v).mpr
    (by rw [mul_comm]; exact x.trans (mul_le_mul_of_nonneg_left y v.le)))

lemma ObservedBands.at_mesh (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M) :
    Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 (observedLimit l τ k M F)) := by
  have h : CauchySeq (fun n => observedDensity l τ k n F M) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨d,w⟩ := g _ ha _ (half_pos he) _ s.1 F M
    refine ⟨d,fun n hn j hj => ?_⟩
    rw [dist_eq_norm]
    exact (w F le_rfl le_rfl s.2 n j hn hj).trans_lt (half_lt_self he)
  obtain ⟨Z,v⟩ := cauchySeq_tendsto_of_complete h
  rw [observedLimit,v.limUnder_eq]
  exact v

theorem ObservedBands.uniform (g : ObservedBands l τ k V) (ha : 0 < a)
    (hv : 0 < V) (M : Shape) :
    TendstoUniformlyOn (fun n F => observedDensity l τ k n F M) (observedLimit l τ k M)
      atTop (ObservationWindow a V M) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have v := mul_pos hv (fraction_pos ha)
  obtain ⟨d,w⟩ := g _ ha _ (half_pos he) (min 1 ((V*fraction a)⁻¹)) (by positivity)
    (((M 0).val:ℝ)/a) M
  filter_upwards [eventually_ge_atTop d] with n hn F s
  obtain ⟨u,t⟩ := ObservationWindow.bounds ha hv s
  refine lt_of_le_of_lt (le_of_tendsto ((g.at_mesh ha s).dist
    (tendsto_const_nhds (x := observedDensity l τ k n F M))) ?_) (half_lt_self he)
  filter_upwards [eventually_ge_atTop d] with j hj
  rw [dist_eq_norm]
  exact w F u t s.2 j n hj hn

theorem ObservedBands.probes (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M)
    {f : Field M → ℂ} (m : Measurable f) {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * observedLimit l τ k M F U ∂prior M)) :=
  observed_probe (g.at_mesh ha s) m b

theorem ObservedBands.normalized (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M) :
    (∫ U, observedLimit l τ k M F U ∂prior M) = 1 := by
  have w := g.probes ha s (measurable_const (a := (1:ℂ))) (C := 1) (fun _ => norm_one.le)
  simp only [one_mul] at w
  apply tendsto_nhds_unique w
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have h := norm_pos_iff.mp (observed_mass l τ k n M s.1)
  simp only [Laws.normalizedProbe,Laws.probe,one_mul]
  exact (div_self h).symm

def fromDensity (Z : DensitySpace M) : Laws M where
  a := Z
  e := fun u => ‖Z u‖
  p := fun u => ‖Z u‖
  ia := L1.integrable_coeFn Z
  ie := (L1.integrable_coeFn Z).norm
  ip := (L1.integrable_coeFn Z).norm

lemma from_density (Z : DensitySpace M) : asDensity (fromDensity Z) = Z := by
  apply Lp.ext
  exact (fromDensity Z).ia.coeFn_toL1

/-- The exact compact transition acting on arbitrary complex L¹ densities. -/
def passDensity (l : ℕ+) (τ F : ℝ) (M : Shape) (Z : DensitySpace (fine l M)) :=
  asDensity ((fromDensity Z).out (Cut.whole l M) (le_max_right (F/τ) 0))

lemma pass_distance (l : ℕ+) (τ F : ℝ) (M : Shape) (Z W : DensitySpace (fine l M)) :
    ‖passDensity l τ F M Z - passDensity l τ F M W‖ ≤ ‖Z-W‖ := by
  have h := apply_ratio (M := M) (le_max_right (F/τ) 0) 1 1 (fromDensity Z) (fromDensity W)
  simp only [one_smul,from_density] at h
  exact h

lemma pass_observed (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (M : Shape) (n : ℕ) :
    passDensity l τ F M (observedDensity l τ k n (l.val*F) (fine l M)) =
      observedDensity l τ k (n+1) F M := by
  let I := observed l τ k n (l.val*F) (fine l M)
  let Z := I.trace⁻¹ • asDensity I
  let c := Cut.whole l M
  let h := le_max_right (F/τ) (0:ℝ)
  have e : (I.out c h).trace = I.trace := Cut.exact h I.ia
  change asDensity ((fromDensity Z).out c h) = (I.out c h).trace⁻¹ • asDensity (I.out c h)
  rw [e]
  have v := apply_ratio (M := M) h 1 I.trace⁻¹ (fromDensity Z) I
  rw [one_smul,one_smul,from_density,show Z = I.trace⁻¹ • asDensity I from rfl,sub_self,
    norm_zero] at v
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))

theorem ObservedBands.consistent (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M) :
    passDensity l τ F M (observedLimit l τ k (fine l M) (l.val*F)) =
      observedLimit l τ k M F := by
  have y : l.val*F ∈ ObservationWindow a V (fine l M) :=
    ⟨mul_pos (by positivity) s.1,enlarge_window s.2 l⟩
  have w := tendsto_iff_norm_sub_tendsto_zero.mp (g.at_mesh ha y)
  refine tendsto_nhds_unique ?_ ((g.at_mesh ha s).comp (tendsto_add_atTop_nat 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) w
  simp only [Function.comp_apply,← pass_observed]
  exact pass_distance ..

#print axioms ObservationWindow.bounds
#print axioms ObservedBands.at_mesh
#print axioms ObservedBands.uniform
#print axioms ObservedBands.probes
#print axioms ObservedBands.normalized
#print axioms from_density
#print axioms pass_distance
#print axioms pass_observed
#print axioms ObservedBands.consistent

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
