import LevelSpreadPhase
/-!
# Centering preserves the zero-free test and reduces the price to a field difference
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
open YMCS.Level.Noise YMCS.Ward.Path
variable {P : Plan l 1} {β δ s h t w r u₀ σ α K ρ : ℝ} {A : Field (fine l M) → ℝ}
  {W : Comparison.Window l M} {E : Branch l M β 1 A}
  {g : Frames M} {Z : Field (fine l M)} {d : ℕ}
open YMCS.Contour
variable {I : Laws (fine l M)} {f : Frames (fine l M)} {G : Field (fine l M) → ℝ}
  {k : ℕ} {R J τ η θ κ D : ℝ} {p₀ : PhaseConstants}
theorem tilt_center (ρ : ℝ) (G : Field (fine l M) → ℝ) (f : Frames (fine l M))
    (V : Field M) (m : Field (fine l M) → ℝ) (z : ℂ) :
    Contour.tilt (prior (fine l M)) m (centered ρ G f V) z =
      Contour.tilt (prior (fine l M)) m (raw G f) z *
        Complex.exp (-(z * (G (ref ρ f V) : ℂ))) := by
  rw [Contour.tilt,Contour.tilt,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (m U : ℂ) * Complex.exp (z * (centered ρ G f V U : ℂ)) = _
  rw [centered,Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,← mul_assoc]

def Osc (G : Field M → ℝ) (r K b : ℝ) :=
  ∀ U V, Small r U → Small r V →
    |G U - G V| ≤ K*(energy U + square U V + b * Forest.count M)

lemma phase_cost (bound : Osc G (2*ρ) K b) (hr : 0 < ρ) (hk : 0 ≤ K)
    (sm : Small ρ (aligned f Y)) (V : Field M) :
    |centered ρ G f V Y| ≤ K*((1+price l) * energy Y +
      price l * Joint.noise (V*(Vacuum.predict l M Y)⁻¹) + b * Forest.count (fine l M)) := by
  have e := bound _ _ (small_mono sm (by linarith)) (clip_small hr (rotate f (spread l V)))
  refine e.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hk)
  rw [aligned_energy]
  exact (add_le_add_right (reference f Y V sm) _).trans_eq (by ring)

def Test (W : Comparison.Window l M) (I : Laws (fine l M)) (G : Field (fine l M) → ℝ)
    (ρ s t R : ℝ) :=
  ∀ V ∈ Noise.region M s, ∀ f, (∀ Y, W.cut.K t Y V ≠ 0 → Small ρ (aligned f Y)) →
    ∀ z ∈ Metric.ball (0:ℂ) (2*R),
      Contour.tilt (prior (fine l M)) (weight W t I V) (raw G f) z ≠ 0

#print axioms tilt_center
#print axioms phase_cost

end Spread

end YMCS.Level.PureGuard
