import LevelSpreadReference
import LevelFundPay
/-!
# Measurable centered phase lifts for a single coarse field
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
def ChartPhase (I : Laws M) (ρ : ℝ) (G : Field M → ℝ) :=
  Measurable G ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ U, Small ρ U →
    (‖I.a U‖ : ℂ) * Complex.exp (Complex.I * (G U : ℂ)) = c * I.a U

def raw (G : Field (fine l M) → ℝ) (f : Frames (fine l M)) (U : Field (fine l M)) :=
  G (aligned f U)

def centered (ρ : ℝ) (G : Field (fine l M) → ℝ) (f : Frames (fine l M))
    (V : Field M) (U : Field (fine l M)) := raw G f U - G (ref ρ f V)

lemma measured (ph : ChartPhase I ρ G) (f : Frames (fine l M)) (V : Field M) :
    AEMeasurable (centered ρ G f V) (prior (fine l M)) :=
  ((ph.1.comp (aligned_cont f).measurable).sub measurable_const).aemeasurable

theorem lifted (ph : ChartPhase I ρ G) (inv : Slice.Admitted I.a)
    (sm : ∀ U, W.cut.K t U V ≠ 0 → Small ρ (aligned f U)) :
    LiftedAt W t I V (centered ρ G f V) := by
  obtain ⟨_,c,hc,h⟩ := ph
  let z := Complex.exp (-(Complex.I * (G (ref ρ f V) : ℂ)))
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  refine ⟨c*z,by rw [norm_mul,hc,hz,one_mul],?_⟩
  intro U hu
  have eq := h _ (sm U hu)
  have q : I.a (aligned f U) = I.a U := by rw [aligned,inv.inv,Vacuum.project,inv.inv]
  rw [q] at eq
  rw [centered,raw,Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,← mul_assoc,eq]
  exact mul_right_comm _ _ _

#print axioms measured
#print axioms lifted

end Spread

end YMCS.Level.PureGuard
