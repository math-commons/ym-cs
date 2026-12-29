import LevelSpreadCommon
import LevelInnerGuard
/-!
# Uniform small offset and input collar suffice on all tall grids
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
def CommonAt (P : Plan l 1) (ρ u₀ δ : ℝ) (z : ℕ) :=
  ∀ {M : Shape} {β : ℝ} {A : Field (fine l M) → ℝ} {G : Dens (fine l M)}
    {F : Dens M} {B : Branch l M β 1 A} {i : ℕ}
    {E : Branch l M β 1 (candidate i P.t β A G)} {W : Comparison.Window l M}
    {a h s p w r t : ℝ} {d m : ℕ}, Tall z M → Tall m M →
    Buffered P a h s δ p w r u₀ d m → KernelAt P i G F B E →
    0 < t → Physical E W (P.q/2) t δ →
    Guards (trimTube W h) a s r → Back (trimTube W h) h d →
    ∀ q, SharedFrame (trimTube W h) q s ρ

theorem select (P : Plan l 1) (hr : 0 < ρ) :
    ∃ z limit narrow, 0 < limit ∧ 0 < narrow ∧ ∀ u₀ δ, 0 < u₀ → u₀ ≤ limit →
      0 < δ → δ ≤ narrow → CommonAt P ρ u₀ δ z := by
  have core := P.core
  have rate : 0 < P.s/4 := div_pos core.rate (by norm_num)
  obtain ⟨α,L,i,j,roots⟩ := choose_root l core.lower core.upper rate (abs_nonneg P.fee)
  obtain ⟨z,b,pb,small⟩ := GaugeCover.input (ρ/2) (half_pos hr)
  obtain ⟨u,hU,motion⟩ := small_motion (by positivity : 0 < ρ/4)
  refine ⟨z,Real.sqrt (2*b)/4,(u/2)/L,by positivity,by positivity,?_⟩
  intro u₀ δ hu high hd fin M β A G F B n E W a h s p w r t d m tall ready buf k ht ph guards back q
  have j₀ := buf.inner ready back guards
  have price : Joint.outer u₀ ≤ b := by
    have e : 4*u₀ ≤ Real.sqrt (2*b) := by linarith only [high]
    have f := pow_le_pow_left₀ (by positivity) e 2
    rw [Real.sq_sqrt (by positivity)] at f
    unfold Joint.outer
    linarith only [f]
  have fee : L*δ < u := by
    rw [mul_comm]
    exact ((le_div_iff₀ j).mp fin).trans_lt (half_lt_self hU)
  refine common k.kinetic (roots (positive_moment k.kinetic)) i ph ht hd.le
    (half_lt_self core.pos).le buf.choice.space.core motion hr fee j₀ ?_ q
  intro Y hy
  exact small _ (fun k => (tall k).trans (Nat.le_mul_of_pos_left _ l.prop)) Y
    (fun x e f => (hy x e f).trans price)

#print axioms select

end Spread

end YMCS.Level.PureGuard
