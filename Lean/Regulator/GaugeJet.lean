import JetLimit

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {X J : Type*} (F : Series X) (A : X → Series J) {d : ℕ}

variable [Fintype X] (start : ∀ m : X →₀ ℕ, (slots m).card < 2 → entry m F = 0)
    {V : ℝ → X → Series J} (g : X → Series J)

abbrev line := 𝓝[≠] (0:ℝ)

lemma fits (h : Tendsto V line (𝓝 A)) : ∀ᶠ t in line, |t| * ‖V t‖ ≤ 1 := by
  have z : Tendsto (fun s => |s| * ‖V s‖) line (𝓝 0) := by
    simpa using (show Tendsto id line (𝓝 (0:ℝ)) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).abs.mul h.norm
  exact z.eventually (ge_mem_nhds zero_lt_one)

include start
theorem extract {s : ℝ} (h : |s| * ‖A‖ ≤ 1) (hs : s ≠ 0) :
    (s^2)⁻¹ • subst F (s • A) = rest F A 2 s := by
  have a : HasSum (block F (s • A)) (s^2 • rest F A 2 s) := by
    refine ((has F A h 2).const_smul (s^2)).congr_fun ?_
    intro m
    rw [block_scale,scaled]
    split
    · next hd =>
      rw [smul_smul,← pow_add,Nat.add_sub_of_le hd]
    · next hd =>
      rw [block,start m (lt_of_not_ge hd),atom,AddMonoidAlgebra.single_zero,
        UniformSpace.Completion.coe_zero,zero_mul,smul_zero,smul_zero]
  rw [subst,a.tsum_eq,inv_smul_smul₀ (pow_ne_zero _ hs)]

theorem quadratic (h : Tendsto V line (𝓝 A)) :
    Tendsto (fun s => (s^2)⁻¹ • subst F (s • V s)) line (𝓝 (jet F A 2)) := by
  refine (coefficients F A h (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) 2).congr' ?_
  filter_upwards [fits A h,self_mem_nhdsWithin] with s he hs
  exact (extract F _ start he hs).symm

omit start
/-- A second-order parametrization of the vacuum orbit, and paths
taking a first-order perturbation U to U+g with the same value. -/
structure Pure : Prop where
  path : ∃ V : ℝ → X → Series J, ∃ B, Tendsto V line (𝓝 B) ∧
    ∀ᶠ s in line, subst F (s • (g + s • V s)) = 0

def Slides := ∀ U : X → Series J, ∃ V : ℝ → X → Series J,
  Tendsto V line (𝓝 (U+g)) ∧
    ∀ᶠ s in line, subst F (s • V s) = subst F (s • U)

include start in
theorem sideways (h : Slides F g) :
    jet F A 2 = jet F (A-g) 2 := by
  obtain ⟨V,hv,e⟩ := h (A-g)
  rw [sub_add_cancel] at hv
  refine tendsto_nhds_unique (quadratic F A start hv)
    ((quadratic F (A-g) start tendsto_const_nhds).congr' ?_)
  filter_upwards [e] with s hs
  rw [hs]

end
end YMCS.Ward
