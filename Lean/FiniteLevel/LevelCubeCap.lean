import LevelCubeValue
/-!
# From physical angular coordinates to the whole output cap
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace CubeTest
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
open Vacuum.Angular
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}
def Check (ν : Measure Colour.Triple) (E : Branch l M β 1 A)
    (I : Laws (fine l M)) (h δ t R : ℝ) :=
  ∀ u : Space M, ‖u‖ ≤ h/2 →
    ∀ Z : Form (Slice.bare l M 1 (normalizedAction β A) (lift u) (E.center (lift u))),
      NoZeros ν Z I t (δ/t) R

lemma heat_eq (hs : 0 < s) : heat 1 (√s)⁻¹ = s := by
  rw [heat,one_mul,inv_pow,Real.sq_sqrt hs.le,inv_inv]

theorem test {H C D : ℝ} (hs : 0 < s) (hd : 0 < δ)
    (inv : Slice.Admitted I.a) (live : Orbit.Live I G ρ)
    (hp : 0 < h) (inside : Inside h q) (cover : Noise.region M a ⊆ tube M (h/2))
    (core : Kinetic E H C (2*q) t D) (hq : 0 < q)
    (ph : Physical E W q (√s)⁻¹ δ)
    (ck : Check ν E I h δ (√s)⁻¹ R) :
    Spread.Test (trimTube W h) I G ρ a s R := by
  intro V hv f frame z hz
  obtain ⟨g,u,hu,e⟩ := cover hv
  have v : Small q (lift u) := inside (hu.trans (half_le_self hp.le))
  obtain ⟨Z,_⟩ := (core.matched.2.2.1 _ (small_mono v (by linarith : q ≤ 2*q))).2
  have in₀ : lift u ∈ tube M h :=
    tube_small (by rw [inverse_coords]; exact hu.trans (half_le_self hp.le))
      (by rw [inverse_coords])
  have eq := trim_same (ph _ v Z) in₀
  have hs₀ := inv_pos.mpr (sqrt_pos.mpr hs)
  change value (trimTube W h) I s V G f z ≠ 0
  rw [← CubeTest.turn live.1.1 inv _ _ _ g,← e]
  have ok := FitsFrame.turn (show FitsFrame (trimTube W h) V f s ρ from frame) g
  rw [← e] at ok
  have hs₁ := heat_eq hs
  rw [← hs₁] at ok ⊢
  exact to_value eq hs₀ (div_pos hd hs₀) inv live ok (ck u hu Z) hz

#print axioms test

end CubeTest

end YMCS.Level.PureGuard
