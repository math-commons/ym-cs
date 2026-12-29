import CurlRemainderTest
import SpectralRadiusCriterion

namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Sequence
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {τ : ℝ}

/-- The residual sample test and the two classical Taylor bounds suffice
for the unmarked analytic iteration. The sample constants precede dilation. -/
theorem remainder_radius {s T : ℝ} (ht : 0 < τ) (hs : 0 < s) (hT : 0 < T) :
    ∃ L₀ L : ℝ, 1 ≤ L₀ ∧
    ∀ l : ℕ+, L < l.val → Frequency.RemainderTest l τ s T →
      Uniform l τ 3 → Uniform l τ 4 → ClosedDisk l τ L₀ := by
  obtain ⟨r,D,p,g,h,w⟩ := Frequency.from_remainders hs hT ht
  obtain ⟨L₀,L,e,f⟩ := spectral_radius ht p g h.le
  refine ⟨L₀,max L 1,e,?_⟩
  intro l a b
  obtain ⟨u,v⟩ := max_lt_iff.mp a
  have : 1 < l.val := by exact_mod_cast v
  exact f l u (w l (by omega) b)

end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Sequence
