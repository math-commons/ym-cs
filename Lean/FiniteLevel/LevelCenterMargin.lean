import LevelCenterLower
/-!
# From an extensive upper bound to nonvanishing of a complex integral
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
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}

structure Margin (H b : ℝ) : Prop where
  one : 1 ≤ H
  room : 80*H ≤ b

variable {T : ℝ} {Z Y : ℂ}

lemma Margin.double (m₀ : Margin H b) (u : ℝ) : 2 * exp u ≤ exp (u+H) := by
  rw [exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp H,m₀.one]) (exp_pos _).le

theorem Margin.high (m₀ : Margin H b) (mass : T ≤ exp (L+H)) (trace : ‖Z‖ ≤ T)
    (err : ‖Y-Z‖ ≤ T / exp (4*b)) : ‖Y‖ ≤ exp (L+2*H) := by
  have v : T / exp (4*b) ≤ T := div_le_self ((norm_nonneg _).trans trace)
    (one_le_exp (by linarith only [m₀.one,m₀.room]))
  refine (norm_le_norm_sub_add _ Z).trans ?_
  linarith only [err,v,trace,mass,m₀.double (L+H),
    show exp (L+H+H) = exp (L+2*H) by ring_nf]

lemma Margin.low (m₀ : Margin H b) (mass : T ≤ exp (L+H))
    (err : ‖Y-Z‖ ≤ T / exp (4*b)) {u : ℝ}
    (i : L-159*H ≤ u) (floor₀ : exp (u+H) ≤ ‖Z‖) : exp u ≤ ‖Y‖ := by
  have e : T / exp (4*b) ≤ exp u := by
    rw [div_le_iff₀ (exp_pos _),← exp_add]
    exact mass.trans (exp_le_exp.mpr (by linarith only [m₀.room,m₀.one,i]))
  have y₀ := norm_le_norm_sub_add Z Y
  rw [norm_sub_rev] at y₀
  linarith only [floor₀,m₀.double u,err,e,y₀]

theorem Margin.price (m₀ : Margin H b) (mass : T ≤ exp (L+H))
    (err : ‖Y-Z‖ ≤ T / exp (4*b)) (floor₀ : exp (L-79*(2*H)) ≤ ‖Y‖) :
    T ≤ exp (2*b)*‖Z‖ ∧ Z ≠ 0 := by
  rw [norm_sub_rev] at err
  have y₀ : exp (L-159*H) ≤ ‖Z‖ :=
    m₀.low mass err le_rfl (by rwa [show L-159*H+H=L-79*(2*H) by ring])
  refine ⟨?_,norm_pos_iff.mp ((exp_pos _).trans_le y₀)⟩
  refine mass.trans (le_trans ?_ (mul_le_mul_of_nonneg_left y₀ (exp_pos _).le))
  rw [← exp_add,exp_le_exp]
  linarith only [m₀.room]

#print axioms Margin.high
#print axioms Margin.low
#print axioms Margin.price

end YMCS.Level.PureGuard
