import LoopTimeStatic
/-!
# Sparse upper moments force a sharp spectral cutoff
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

variable {ν : Measure Band} [IsFiniteMeasure ν] {g : Band → ℝ} {ρ q C : ℝ}

lemma integrable_band {f : Band → ℝ} (u : Continuous f) : Integrable f ν :=
  u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def Sparse (ν : Measure Band) (g : Band → ℝ) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, (∫ z : Band, z.val^n * g z ∂ν) ≤ C * ρ^n

lemma threshold (p : 0 ≤ ρ) (b : ρ < q) (u : Continuous g) (v : 0 ≤ g)
    (s : Sparse ν g ρ) : ∀ᵐ z : Band ∂ν, q ≤ z.val → g z = 0 := by
  let U := {z : Band | q ≤ z.val}
  let h := U.indicator g
  have m : MeasurableSet U := measurableSet_le measurable_const measurable_subtype_coe
  have ih : Integrable h ν := (integrable_band u).indicator m
  have nh : 0 ≤ h := Set.indicator_nonneg (fun z _ => v z)
  have tq : 0 < q := p.trans_lt b
  obtain ⟨C,e⟩ := s
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p tq.le)
    ((div_lt_one tq).mpr b)).const_mul C
  rw [mul_zero] at d
  have r : (∫ z, h z ∂ν) ≤ 0 := by
    apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds d
    refine e.mono fun n w => ?_
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos tq n),mul_comm,← integral_const_mul]
    refine le_trans (integral_mono (ih.const_mul _) (integrable_band
      ((continuous_subtype_val.pow n).mul u)) ?_) w
    intro z
    change q^n * U.indicator g z ≤ z.val^n * g z
    by_cases k : z ∈ U
    · rw [Set.indicator_of_mem k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tq.le k _) (v z)
    rw [Set.indicator_of_notMem k,mul_zero]
    exact mul_nonneg (pow_nonneg z.property.1 _) (v z)
  have l := (integral_eq_zero_iff_of_nonneg nh ih).mp (le_antisymm r (integral_nonneg nh))
  filter_upwards [l] with z a y
  exact (Set.indicator_of_mem (show z ∈ U from y) g).symm.trans a

theorem cutoff (p : 0 ≤ ρ) (u : Continuous g) (v : 0 ≤ g)
    (s : Sparse ν g ρ) : ∀ᵐ z : Band ∂ν, z.val ≤ ρ ∨ g z = 0 := by
  have d : ∀ᵐ z : Band ∂ν, ∀ n : ℕ, ρ+1/((n:ℝ)+1) ≤ z.val → g z = 0 :=
    ae_all_iff.mpr fun n => threshold p (lt_add_of_pos_right _ (by positivity)) u v s
  filter_upwards [d] with z a
  rcases le_or_gt z.val ρ with b|b
  · exact .inl b
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (sub_pos.mpr b)
  exact .inr (a n (by linarith only [h]))

end Transfer

#print axioms Transfer.integrable_band
#print axioms Transfer.threshold
#print axioms Transfer.cutoff

end YMCS.Torus.WilsonLoop.Time
