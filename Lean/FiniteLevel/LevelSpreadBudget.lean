import LevelSpreadTilt
/-!
# Choosing the tilt radius before the mesh and level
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
def Rates (l : ℕ+) (K τ κ : ℝ) :=
  2*K*(1+price l) ≤ τ*κ ∧ 2*K*price l ≤ τ/(2*l.val) ∧ 2*K ≤ τ

theorem rates (l : ℕ+) (K : ℝ) (hk : 0 < κ) : ∃ τ, 0 < τ ∧ Rates l K τ κ := by
  let τ := max (max 1 (2*K)) (max (2*K*(1+price l)/κ) (2*K*price l*(2*l.val)))
  have h : 0 < (l.val : ℝ) := by exact_mod_cast l.prop
  exact ⟨τ,lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _)),
    (div_le_iff₀ hk).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (le_div_iff₀ (by positivity)).mpr ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans (le_max_left _ _)⟩

theorem funding (hr : Rates l K τ κ) (hp : 0 < τ) (hk : 0 < k)
    (hc : 0 ≤ K) (hb : 0 < β) (flat : β*b ≤ 1)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    2 * Joint.radius β τ k * (K*k*((1+price l)*x + price l*y + b*v)) ≤
      v + κ*β*x + (β/l.val)/2*y := by
  have a₀ := mul_le_mul_of_nonneg_right hr.1 (show 0 ≤ β*x by positivity)
  have b₀ := mul_le_mul_of_nonneg_right hr.2.1 (show 0 ≤ β*y by positivity)
  have c₀ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left flat (show 0 ≤ 2*K by positivity)).trans
      (by simpa using hr.2.2 : 2*K*1 ≤ τ)) hv
  have lk : 0 < (k:ℝ) := by exact_mod_cast hk
  have q : 2 * Joint.radius β τ k * (K*k*((1+price l)*x + price l*y + b*v)) =
      (2*K*(1+price l)*(β*x) + 2*K*price l*(β*y) + 2*K*(β*b)*v) / τ := by
    unfold Joint.radius
    field_simp
  rw [q,div_le_iff₀ hp]
  refine (add_le_add (add_le_add a₀ b₀) c₀).trans_eq ?_
  have pl : 0 < (l.val : ℝ) := by exact_mod_cast l.prop
  field_simp
  ring

#print axioms rates
#print axioms funding

end Spread

end YMCS.Level.PureGuard
