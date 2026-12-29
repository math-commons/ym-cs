import ReplicaOutside
/-!
# Translate bounds for a single positive two-copy reading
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

def penalty (S : ℝ) (I : Laws M) := ‖I.trace‖ + exp (-(8*S)) * I.mass

lemma penalty_nn (S : ℝ) (I : Laws M) : 0 ≤ penalty S I := by
  rw [penalty,← density_mass]
  positivity

lemma cut (hS : 0 ≤ S) (e : TestAt N S I) (n₀ : 8*S ≤ (N:ℝ)*w/2)
    (x y : Field M) :
    ‖∫ g, I.a (x*g*y) ∂clipped M w N‖ ≤ exp (S/8) * penalty S I := by
  rw [translate]
  let G := fun V => (overlap N (V*(x*y)⁻¹):ℂ)*I.a V
  have z := integral_add_compl (μ:=prior M) (f:=G)
    (s:=hits (x*y) w) (Patch.neighborhood _ _ _).1 (integrable N I (x*y))
  change _ + _ = centred N I (x*y) at z
  rw [eq_sub_of_add_eq z,penalty,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add (all_centres e _) ((outside n₀ _ _).trans ?_))
  exact le_mul_of_one_le_left (by rw [← density_mass]; positivity)
    (Real.one_le_exp_iff.mpr (by positivity))

theorem tests (hS : 0 ≤ S) (e : TestAt N S I) (n₀ : 8*S ≤ (N:ℝ)*w/2)
    (hm : exp (-(S/8)) ≤ (clipped M w N).real Set.univ) :
    Tests (clipped M w N) I.a (exp (S/4)*penalty S I) := by
  intro x y
  have p : MeasurePreserving (fun z => x*z*y) (prior M) (prior M) := fixed_frame _ _
  refine ⟨(p.integrable_comp_of_integrable I.ia).restrict.mono_measure (clip_le _ _ _),?_⟩
  refine (cut hS e n₀ x y).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (exp_pos _).le (penalty_nn _ _))))
  rw [mul_right_comm, ← Real.exp_add, show S/4 + -(S/8) = S/8 by ring]

#print axioms tests

end Replica

end Probe
end YMCS.Level.PureGuard

