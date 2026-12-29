import CurlInterpolation

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

variable {s T : ℝ}
namespace SampleTriple

def Fits (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M)) (i j : Axis)
    (r : Mode M) (t : SampleTriple s T) (z : ℂ) : Prop :=
  (r = 0 → t.L z = 1) ∧ (r ≠ 0 → ∃ p ∈ Cells.fiber l r,
    (∀ b, Cells.symbol l M p b ≠ 0) ∧ t.L z = commonFactor l M x i j p ∧
    t.U z = otherTerms l τ C x j i p r ∧ t.V z = otherTerms l τ C x i j p r)

theorem line_match (X : Datum) {C : Schur.Cov (fine l X.grid)}
    (x : Site (fine l X.grid)) (t : SampleTriple s T) {a : Mode X.grid} {z : ℂ}
    (g : Along a X.dir z) (h : Schur.Positive (Schur.step l X.grid τ C))
    (f : X.Realizes τ (Schur.step l X.grid τ C)) (d : X.den τ z ≠ 0)
    (m : X.q+a = 0 → X.mass z = 0) (y : Fits l τ C x i j (X.q+a) t z)
    (u v : Axis) :
    t.line τ X i j u v z = regularFaces l τ C x i j u v (X.q+a) := by
  rw [line,regularFaces,X.pos_mesh g,X.neg_mesh g]
  by_cases p : X.q+a = 0
  · simp [p,y.1 p,m p,Schur.zero_k,diagonal,residual]
  obtain ⟨r,e,w,L,U,V⟩ := y.2 p
  obtain ⟨u₁,u₂⟩ := regular_parts x i j r (X.q+a) e p w h
  have a₁ := X.mass_ne g p
  have a₂ : (Schur.step l X.grid τ C (X.q+a) i:ℂ) ≠ 0 := by exact_mod_cast (h _ i).ne'
  rw [u₁,u₂,L,U,V,X.metric_mesh τ h f g p d,X.cov_mesh τ f g p i,X.cov_mesh τ f g p j]
  rw [mul_div_mul_left _ _ a₁,
    show X.mass z / (X.mass z * (Schur.step l X.grid τ C (X.q+a) i:ℂ)) =
      (Schur.step l X.grid τ C (X.q+a) i:ℂ)⁻¹ by field_simp,← div_eq_mul_inv]

end SampleTriple

/-- The remaining scalar sample condition. Only one alias on each shifted
mesh needs special treatment. No sample of its input covariance is required. -/
def RemainderTest (l : ℕ+) (τ s T : ℝ) :=
  ∀ {N : Shape} {β : ℝ} {C : Schur.Cov (fine l N)}, Schur.Orbit τ (fine l N) β C →
  ∀ (x : Site (fine l N)) (i j k : Axis) (q : Mode N), ∃ t : SampleTriple s T,
    ∀ {a : Mode N} {z : ℂ}, Along a k z → ‖z‖ ≤ s →
      SampleTriple.Fits l τ C x i j (q+a) t z

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
