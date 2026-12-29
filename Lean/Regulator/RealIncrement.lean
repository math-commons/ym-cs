import RealRatio
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

namespace ThreeSources
variable [LinearOrder (Free l M)] {W : Form (Slice.bare l M τ A V U)}
    (r : ThreeSources Y W P q) {D : Window l M}

open YMCS.SourceRows

/-- Only a real two-sided estimate on the actual integration domain.
The additive residual can pay for short periodic images. -/
def RealBound (Y : Laws (fine l M)) (W : Form (Slice.bare l M τ A V U))
    (P : Parameters) (q K J : ℝ) :=
  ∀ X ∈ Window.balls l M (P.δ/P.t),
    |q * (Y.loss (moved W P.t X) - Y.loss U)| ≤ K * YMCS.PhysicalRows.square P X + J

include r in
theorem increment (p : Setup P Q q) (j : Identifies D W P.t (P.δ/P.t))
    (hs : 0 ≤ heat τ P.t) (h : Y.Regular) (y : Y.good) (v : Y.live U)
    (k : 0 ≤ K) (e : RealBound Y W P q K J) :
    (Y.out D.cut hs).live V ∧
    |(Y.out D.cut hs).loss V - Y.loss U| ≤
      (2+K/2) * ((Fintype.card (Free l M):ℝ)/q^2) + J/q := by
  have a := use_expansion volume triple_dim r.phys
  have b := use_expansion volume triple_dim r.empty
  have c := use_expansion volume triple_dim r.paired
  have t := use_expansion volume triple_dim (probe p r.phys)
  rw [p.step,p.size] at t
  have x := r.signed_value.integrate W volume
  have y₁ := r.empty_value.integrate W volume
  have z := r.paired_value.integrate W volume
  have d := div_pos (P.tp.trans_le P.td) P.tp
  have f := j.increment W volume P.tp d hs h y v
    (x.symm ▸ a.unit) (y₁.symm ▸ b.unit) (z.symm ▸ c.unit)
  refine ⟨f.1,?_⟩
  rw [f.2,x,y₁,z]
  apply cancel_real (zero_lt_one.trans_le p.large) k a b c t
  filter_upwards [product_ae (l := l) (M := M) volume d] with X hx
  rw [(r.difference y X hx).2,Complex.ofReal_re]
  exact e X hx

end ThreeSources

end
end YMCS.Torus.Vacuum.Comparison
