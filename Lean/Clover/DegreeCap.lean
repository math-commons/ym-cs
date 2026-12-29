import DegreeTrade
/-!
# A linear degree and the stronger cap ratio at the physical step
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}
theorem from_last {J : Laws (fine l M)}
    (f : Fits M β S) (p : 0 ≤ β)
    (e : TestAt (order β S) S (J.out (Cut.whole l M) p))
    (t₀ : (J.out (Cut.whole l M) p).trace ≠ 0)
    (w₀ : J.mass ≤ 4 * exp (S/2) * I.mass)
    (v : ‖asDensity (J.out (Cut.whole l M) p) - asDensity I‖ ≤ I.mass / exp (4*S)) :
    I.mass ≤ exp S * ‖I.trace‖ ∧ I.trace ≠ 0 := by
  let F := J.out (Cut.whole l M) p
  have hT : 0 ≤ I.mass := by rw [← density_mass]; positivity
  have hL : I.mass ≤ F.mass + I.mass / exp (4*S) := by
    rw [← density_mass I, ← density_mass F]
    rw [← density_mass I] at v
    rw [add_comm]
    exact (norm_le_norm_sub_add (asDensity I) (asDensity F)).trans
      (add_le_add_left ((norm_sub_rev ..).le.trans v) _)
  have hY : ‖F.trace‖ ≤ ‖I.trace‖ + I.mass / exp (4*S) := by
    have h₀ : ‖F.trace - I.trace‖ ≤ I.mass / exp (4*S) := by
      rw [← sub_density,density_mass] at v
      exact (Laws.diff_trace _ _).trans v
    rw [add_comm]
    exact (norm_le_norm_sub_add F.trace I.trace).trans (add_le_add_left h₀ _)
  have u : F.mass ≤ I.mass / exp (4*S) + I.mass := by
    have z := norm_le_norm_sub_add (asDensity F) (asDensity I)
    rw [density_mass,density_mass] at z
    exact z.trans (add_le_add_left v _)
  have y : penalty S F ≤ ‖I.trace‖+exp (-(8*S))*F.mass + I.mass / exp (4*S) := by
    rw [penalty,add_right_comm ‖I.trace‖]
    exact add_le_add_left hY _
  have big := divide_square hT (penalty_nn S F) f.large₀ hL w₀ (square f p e)
  have charge := close f.large₀ hT u y big
  refine ⟨charge, fun z => ?_⟩
  rw [z,norm_zero,mul_zero] at charge
  rw [z,norm_zero,le_antisymm charge hT,zero_div,add_zero] at hY
  exact t₀ (norm_le_zero_iff.mp hY)

theorem passage (f : Passage P a h s δ p w r d i x y)
    (t : Fits y.shape y.coupling (σ*y.coupling))
    (e : TestAt (order y.coupling (σ*y.coupling)) (σ*y.coupling) (uncut l k (i+1) y))
    (t₀ : (uncut l k (i+1) y).trace ≠ 0)
    (w₀ : (uncut l k i x).mass ≤ 4 * exp (σ*y.coupling/2) * capMass s y)
    (v : ‖asDensity (uncut l k (i+1) y) - asDensity (held s y)‖ ≤
      capMass s y / exp (4*(σ*y.coupling))) :
    capMass s y ≤ exp (σ*y.coupling) * ‖capTrace s y‖ ∧ capTrace s y ≠ 0 := by
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    have eq : (l.val:ℝ) * (β/l.val) = β :=
      mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
    simp only [uncut,observed,div_one,max_eq_left pos.le,eq] at e t₀ w₀ v
    exact from_last t pos.le e t₀ w₀ v


#print axioms from_last
#print axioms passage

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

