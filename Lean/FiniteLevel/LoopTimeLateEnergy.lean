import LoopTimeHeat
/-!
# A sharp decay exponent from arbitrarily late Rayleigh tests on a single vector
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

open CommonTime
variable {μ : ℝ}

lemma profile_step (u : E) (s t : ℝ≥0) :
    profile A μ u ((s:ℝ)+t) =
    Real.exp (2*(s:ℝ)*μ) * profile A μ (A.T s u) t := by
  rw [profile,profile,← mul_assoc,← Real.exp_add,← NNReal.coe_add,Real.toNNReal_coe,
    Real.toNNReal_coe,add_comm s,A.law,NNReal.coe_add]
  ring_nf

lemma step_profile_anti {u : E} (k : sharp A μ u) (s : ℝ≥0) {t : ℝ} (q : 0 ≤ t) :
    profile A μ u ((s:ℝ)+t) ≤ profile A μ u s := by
  have l := fast_shift A (μ:=μ) (x:=u) k s
  have h := (profile_sharp A μ _).mp l t.toNNReal
  rw [profile_zero,Real.coe_toNNReal _ q] at h
  have e := profile_step A (μ:=μ) u s t.toNNReal
  rw [Real.coe_toNNReal _ q] at e
  rw [e]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
    (by rw [profile,Real.toNNReal_coe])

variable [CompleteSpace E] {x y : support A}

lemma rayleigh_of_sharp (h : energyGraph (reduced A) x y)
    (k : sharp (reduced A) μ x) {t : ℝ≥0} (p : 0 < t) :
    Rayleigh (reduced A) μ x y t := by
  rw [← derivative_iff A μ h p]
  have d := profile_derivative A μ h (NNReal.coe_pos.mpr p)
  rw [d.deriv]
  refine le_of_tendsto d.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hr))
    (sub_nonpos.mpr (step_profile_anti _ k _ (le_of_lt hr)))

lemma below_endpoint (h : energyGraph (reduced A) x y) {t : ℝ≥0} (p : 0 < t)
    (k : Rayleigh (reduced A) μ x y t) {s : ℝ≥0} (a : s ≤ t) :
    profile (reduced A) μ x s ≤ profile (reduced A) μ x 0 := by
  have c := profile_convex (reduced A) μ x
  have r := (derivative_iff A μ h p).mpr k
  have b := (c.slope_le_deriv (Set.self_mem_Ici) (NNReal.coe_nonneg t)
    (NNReal.coe_pos.mpr p) (profile_derivative A μ h (NNReal.coe_pos.mpr p)).differentiableAt).trans r
  rw [slope_def_field,sub_zero,div_le_iff₀ (NNReal.coe_pos.mpr p),zero_mul,sub_nonpos] at b
  refine (c.le_on_segment (Set.self_mem_Ici) (NNReal.coe_nonneg t) ?_).trans_eq
    (max_eq_left b)
  rw [segment_eq_Icc (NNReal.coe_nonneg t)]
  exact ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr a⟩

theorem rayleigh_criterion (μ : ℝ) (h : energyGraph (reduced A) x y) :
    sharp (reduced A) μ x ↔ ∃ᶠ n : ℕ in atTop, Rayleigh (reduced A) μ x y n := by
  constructor
  · intro k
    exact ((eventually_gt_atTop (0:ℕ)).mono fun n p =>
      rayleigh_of_sharp A h k (show 0 < (n:ℝ≥0) by exact_mod_cast p)).frequently
  intro k
  apply (profile_sharp _ _ _).mpr
  intro s
  obtain ⟨m,d⟩ := exists_nat_gt s
  obtain ⟨n,b,c⟩ := (k.and_eventually (eventually_ge_atTop m)).exists
  have w := d.trans_le (Nat.cast_le.mpr c)
  exact below_endpoint A h (bot_le.trans_lt w) b w.le

end Transfer

#print axioms Transfer.profile_step
#print axioms Transfer.step_profile_anti
#print axioms Transfer.rayleigh_of_sharp
#print axioms Transfer.below_endpoint
#print axioms Transfer.rayleigh_criterion

end YMCS.Torus.WilsonLoop.Time
