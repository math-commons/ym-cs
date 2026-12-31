import PhysicalParity
/-!
# Check the result against the bare level-one integral

This restatement removes the named continuum function and writes out the
positive denominator, the imaginary determinant and both clovers. It uses
the explicit refinement at every physical separation, with the mesh
threshold allowed to depend on that separation.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover
open Grid YMCS.Marked

theorem bare_ratio_check {g : ℝ} (hg : 0 < g) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ j in atTop,
          let m := separationIndex v l u
          let d := L / (8*v.val*(l.val:ℝ)^u)
          let o := obs m j hL
          let a := o.grid.a
          let β := 4 / (a*g)
          let I := ∫ U : Field o.grid.sides, gauge β U * (dirac U).det.im *
            (Y β U (o.node 0) diagonal).re * (Y β U (o.node 1) shear).re ∂prior o.grid.sides
          0 < (Z o.grid.sides β 1).re * a^6 ∧
            |d^5 * (I / ((Z o.grid.sides β 1).re * a^6)) -
              (-(3*g)/(32*Real.pi^3))| < ε := by
  obtain ⟨l,p,s,h⟩ := fixed_cube_coefficient hg
  refine ⟨l,p,s,?_⟩
  filter_upwards [h] with L f hL
  filter_upwards [f hL] with v a ε hε
  have h₁ := a.2.2 1 (by decide) le_rfl
  rw [Int.cast_one,mul_one] at h₁
  filter_upwards [Metric.tendsto_nhds.1 h₁ _ (half_pos hε)] with u hu
  let m := separationIndex v l u
  have h₂ := scaled_limit m hg hL
  filter_upwards [Metric.tendsto_nhds.1 h₂ _ (half_pos hε)] with j hj
  refine ⟨scale_pos hg (obs m j hL),?_⟩
  have z := lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add hj hu)
  rw [add_halves,Real.dist_eq] at z
  have e : distance L (fraction m) = L/(8*v.val*(l.val:ℝ)^u) := by
    simp [m,separationIndex,distance,fraction]
    ring
  rw [scaled,e] at z
  exact z

#print axioms bare_ratio_check
end YMCS.Torus.ParityClover
end
