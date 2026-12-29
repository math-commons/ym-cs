import LoopTimeCore
/-!
# Convex exponential weights for continuous-time Rayleigh tests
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

open Real

def profile (μ : ℝ) (x : E) (t : ℝ) : ℝ := exp (2*t*μ) * ‖A.T t.toNNReal x‖^2

lemma profile_at (μ : ℝ) (x : E) (t : ℝ≥0) :
    profile A μ x t = (CommonTime.weight A μ x t)^2 := by
  rw [profile,CommonTime.weight,Real.toNNReal_coe,mul_pow,pow_two (exp _),← exp_add]
  ring_nf

lemma profile_zero (μ : ℝ) (x : E) : profile A μ x 0 = ‖x‖^2 := by
  simp [profile,A.start]

lemma profile_sharp (μ : ℝ) (x : E) :
    CommonTime.sharp A μ x ↔ ∀ t : ℝ≥0, profile A μ x t ≤ profile A μ x 0 := by
  constructor
  · intro h t
    rw [profile_at,profile_zero]
    exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (norm_nonneg _)) (CommonTime.bound A h t) _
  intro h
  apply (CommonTime.sharpen A).mp
  refine ⟨‖x‖,fun t => ?_⟩
  have b := h t
  rw [profile_at,profile_zero] at b
  exact le_of_sq_le_sq b (norm_nonneg _)

private lemma pointwise (μ z : ℝ) (hz : 0 ≤ z) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => exp (2*t*μ) * z^(t+t)) := by
  refine ⟨convex_Ici _,?_⟩
  intro s hs t ht a b ha hb hab
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  simp only [smul_eq_mul]
  rcases hz.eq_or_lt with c|c
  · subst z
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_add] at hab
      simp [← e,hab]
    rcases hb.eq_or_lt with f|f
    · rw [← f,add_zero] at hab
      simp [← f,hab]
    by_cases k : s = 0 ∧ t = 0
    · simp [k.1,k.2,hab]
    have w : 0 < a*s + b*t := by
      rcases hs.eq_or_lt with d|d
      · have v : 0 < t := lt_of_le_of_ne ht fun r => k ⟨d.symm,r.symm⟩
        positivity
      positivity
    rw [Real.zero_rpow (x := a*s + b*t + (a*s + b*t)) (by positivity),mul_zero]
    positivity
  simp only [Real.rpow_def_of_pos c,← Real.exp_add]
  let g (t : ℝ) := 2*t*μ + Real.log z * (t+t)
  have m := convexOn_exp.2 (Set.mem_univ (g s)) (Set.mem_univ (g t)) ha hb hab
  simp only [g,smul_eq_mul] at m
  convert m using 2
  ring

variable [CompleteSpace E]

lemma profile_integral (μ : ℝ) (x : E) {t : ℝ} (p : 0 ≤ t) :
    profile A μ x t = ∫ z : Band, exp (2*t*μ) * z.val^(t+t) ∂distribution A x := by
  rw [profile,← echo_norm,← spectral,NNReal.coe_add,Real.coe_toNNReal _ p,integral_const_mul]

theorem profile_convex (μ : ℝ) (x : E) : ConvexOn ℝ (Set.Ici 0) (profile A μ x) := by
  refine ⟨convex_Ici _,?_⟩
  intro s hs t ht a b ha hb hab
  have hu := (convex_Ici (𝕜 := ℝ) 0) hs ht ha hb hab
  rw [profile_integral A _ _ hs,profile_integral A _ _ ht,profile_integral A _ _ hu,
    ← integral_smul,← integral_smul]
  have i (r : ℝ) (p : 0 ≤ r) :
      Integrable (fun z : Band => exp (2*r*μ) * z.val^(r+r)) (distribution A x) := by
    apply Integrable.const_mul
    have c := (mode (r.toNNReal+r.toNNReal)).continuous
    change Continuous (fun z : Band => z.val ^ ((r.toNNReal+r.toNNReal:ℝ≥0):ℝ)) at c
    rw [NNReal.coe_add,Real.coe_toNNReal _ p] at c
    exact integrable_band c
  simp only [smul_eq_mul]
  rw [← integral_add ((i s hs).const_mul a) ((i t ht).const_mul b)]
  exact integral_mono (i _ hu) (((i s hs).const_mul a).add ((i t ht).const_mul b))
    fun z => (pointwise μ z.val z.property.1).2 hs ht ha hb hab

end Transfer

#print axioms Transfer.profile_at
#print axioms Transfer.profile_zero
#print axioms Transfer.profile_sharp
#print axioms Transfer.profile_integral
#print axioms Transfer.profile_convex

end YMCS.Torus.WilsonLoop.Time
