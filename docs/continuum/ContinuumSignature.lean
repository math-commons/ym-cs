import ContinuumParity
import CenteredValue
/-!
# Leading parity-odd continuum signature on a fixed cube

Here g is g₃² and k is the integer determinant level. The continuum
observable uses its fixed-volume normalization. The separation goes to
zero only after taking the mesh limit at each separated pair.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}


def scaledPair (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) (k : ℤ) (u : ℕ) :=
  let m := separationIndex v l u
  distance L (fraction m)^5 * (mixed hg (geom m hL) k).im

lemma scaledPair_eq (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) (k : ℤ) (u : ℕ) :
    scaledPair hL hg v l k u =
      (L/(8*v.val*(l.val:ℝ)^u))^5 * (mixed hg (geom (separationIndex v l u) hL) k).im := by
  unfold scaledPair distance fraction separationIndex
  dsimp
  congr 2
  simp only [Nat.cast_mul,Nat.cast_pow]
  ring

/-- Both strict signs, distinction from pure YM3 at every positive
coupling and the numerical limit on a single choice of cubes and scales. -/
theorem fixed_cube_coefficient (hg : 0 < g) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop,
        leadingMatch hL hg v l ∧
        (∀ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL)) ∧
        ∀ k : ℤ, -1 ≤ k → k ≤ 1 →
          Tendsto (scaledPair hL hg v l k) atTop (𝓝 (-(3*(k:ℝ)*g)/(32*Real.pi^3))) := by
  obtain ⟨l,p,s,h⟩ := fixed_cube_matching hg
  refine ⟨l,p,s,?_⟩
  filter_upwards [h] with L f hL
  filter_upwards [f hL] with v d
  obtain ⟨r,t⟩ := d.2.2 (YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar.centered_value
    g v l (by omega))
  refine ⟨d.1,d.2.1.mono (fun _ a => a.2),?_⟩
  intro k a b
  have m : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases m with rfl|rfl|rfl
  · have e : -(3*((-1:ℤ):ℝ)*g)/(32*Real.pi^3) = -predictedOdd g := by
      unfold predictedOdd
      push_cast
      ring
    rw [e]
    exact t
  · have z : scaledPair hL hg v l 0 = fun _ => (0:ℝ) := by
      funext u
      simp [scaledPair,pure_zero]
    rw [z]
    simp
  · rw [Int.cast_one,mul_one]
    exact r

#print axioms scaledPair_eq
#print axioms fixed_cube_coefficient
end YMCS.Torus.ParityClover.Grid
end
