import VacuumMoment

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

open ResponseKernel

/-- At the vacuum, one set of rates and prices covers every torus,
every positive incoming coupling and every finite Wilson history.
Neither an inherited moment nor an analytic radius is a premise. -/
theorem actual_rows (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ γ D α J R : ℝ, 0 < γ ∧ 0 < α ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A → ∀ (B : Branch l M β τ A),
      ∃ W : Form (bare l M τ (normalizedAction β A) 1 1),
        Moment (anchor l M) W.op γ D ∧
        Moment (anchor l M) (HighForm.root W.symm) α J ∧
        ∀ j, derivativeRow (response B) (α/2) j ≤ R := by
  obtain ⟨m,K,a,d,h⟩ := uniform_force l ht
  obtain ⟨γ,D,g,b,f⟩ := vacuum_moment l ht d.p d.k
  have k := add_pos d.k d.p
  obtain ⟨L,r,t,e⟩ := choose_split d.p k g (1+(K+m)⁻¹*D)
  refine ⟨γ,D,r,longCost l m K r t,longPrice l τ (longCost l m K r t) K r,g,e.pos,?_⟩
  intro N β C A old B
  obtain ⟨W,u⟩ := h old B
  have v := f old W u.control
  have z := long_whitening d u.control g b.le e v
  exact ⟨W,v,z,long_rows B ht W d e.pos z u⟩

end
end YMCS.Torus.Vacuum.Slice
