import Axes

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J L : Type*} [Fintype X] (F : Series X)

open Filter
open scoped Topology

lemma leading (A : X → Series J) (z : value F 0 = 0) {s : ℝ}
    (h : |s| * ‖A‖ ≤ 1) :
    subst F (s • A) = s • rest F A 1 s := by
  have e : subst F (s • A) = rest F A 0 s := by
    rw [subst,rest]
    apply tsum_congr
    intro m
    simp [block_scale,scaled]
  rw [e,reduce F A h 0,zeroJet F A z,zero_add]

theorem first {V : ℝ → X → ℝ} {B : X → ℝ}
    (z : value F 0 = 0) (h : Tendsto V line (𝓝 B)) :
    Tendsto (fun s => s⁻¹ • const Empty (value F (s • V s))) line
      (𝓝 (const Empty (jetC F 1 B))) := by
  have hh : Tendsto (fun s => put (V s)) line (𝓝 (put B)) :=
    (cont_put.tendsto B).comp h
  rw [subform]
  refine (coefficients F _ hh approach 1).congr' ?_
  filter_upwards [fits _ hh,eventual F h,self_mem_nhdsWithin] with s hs e ne
  rw [← e,leading _ _ z hs,inv_smul_smul₀ (show s ≠ 0 from ne)]

def Reversible := ∀ i : X, ∃ V : ℝ → X → ℝ, Tendsto V line (𝓝 (basis i)) ∧
  ∀ᶠ s in line, value F (s • V s) = value F (s • -V s)

theorem absent (center : value F 0 = 0) (flip : Reversible F)
    (m : X →₀ ℕ) (h : (slots m).card < 2) : entry m F = 0 := by
  have e := slots_sum m
  rcases show (slots m).card = 0 ∨ (slots m).card = 1 by omega with h|h
  · rw [card_eq_zero.mp h,sum_empty] at e
    rw [← e,← origin]; exact center
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  rw [hz,sum_singleton] at e
  rw [← e,← linear]
  obtain ⟨V,hv,eq⟩ := flip z.1
  have a := tendsto_nhds_unique (first F center hv)
    ((first F center hv.neg).congr' (by filter_upwards [eq] with s hs; rw [hs]))
  apply faithful
  rw [map_zero]
  have b : put (-basis z.1) = (-1:ℝ) • put (basis z.1) := by rw [← down,neg_one_smul]
  rw [subform,subform,b,jet_scale,pow_one,neg_one_smul] at a
  rw [subform]
  have h2 := eq_neg_iff_add_eq_zero.mp a
  rw [← two_smul ℝ] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end Scalar

end
end YMCS.Ward
