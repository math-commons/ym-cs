import PurePeriods
namespace YMCS.Torus
noncomputable section
open Filter Refinements
open scoped Topology
variable {R g₂ : ℝ} {k : ℤ}

/-- A single refinement rule with moving starting scale, periods and
sites. The log shift in the previous ray filter is zero, so the two
branches of its phase predicate are identical. -/
structure PureReturns (g₂ : ℝ) (k : ℤ) (R b : ℝ) : Prop where
  traces : ∀ L ∈ sizes, ∀ s, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ j, Nonempty (Pressure.Pair (ray (thermalNode (R := R)) b 0 L s)
      (physicalLog g₂ k) (referenceLog g₂ k) volumeRatio (δ j))
  fields : ∀ n (p : Fin n → Label), ∀ X ∈ separated n, ∀ s,
    ∃ (v : ℕ → Observation R n → ℂ) (w : ℕ → ℂ) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ᶠ o in ray fieldNode b 0 X s, dist (reading g₂ k p o) (v j o) ≤ δ j) ∧
      (∀ᶠ j in atTop, Tendsto (v j) (ray fieldNode b 0 X s) (𝓝 (w j)))

namespace PureReturns
variable {b : ℝ}

theorem trace_on (h : PureReturns g₂ k R b) (hR : 0 < R) (hg : 0 < g₂)
    (pos : 0 < b) (hit : PositiveTrace k) (L : Period) (hL : L ∈ sizes) (s : ℝ) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (partition g₂ k) (ray (thermalNode (R := R)) b 0 L s) (𝓝 (z:ℂ)) := by
  letI := Refinements.nonempty _ (thermal_available hR L hL) pos 0 s
  exact partition_convergence (F := ray (thermalNode (R := R)) b 0 L s)
    (fun r => r) hit hg
    ⟨⟨_, (relative_volume hR L).mono_left (finer _ _ _ _ _)⟩,h.traces L hL s⟩

theorem value_on (h : PureReturns g₂ k R b) (hR : 0 < R) (pos : 0 < b)
    (n : ℕ) (p : Fin n → Label) (X : Samples n) (hx : X ∈ separated n) (s : ℝ) :
    ∃ z : ℂ, Tendsto (reading g₂ k p) (ray (fieldNode (R := R)) b 0 X s) (𝓝 z) := by
  letI := Refinements.nonempty _ (field_available hR X hx) pos 0 s
  obtain ⟨v,w,δ,hd,he,ht⟩ := h.fields n p X hx s
  have small : Tendsto (fun j => δ j + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z,_,hz⟩ := FixedGrid.fixed_grid_limit small (FixedGrid.from_reduced he ht)
  exact ⟨z,hz⟩

end PureReturns
end
end YMCS.Torus
