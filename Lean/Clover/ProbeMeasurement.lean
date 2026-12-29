import ProbeBalls
/-!
# The measured variation bound from unnormalized product tests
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

def width (β : ℝ) := ((β^4)⁻¹)^2
structure Ready (M : Shape) (β S : ℝ) : Prop where
  pos : 0 < β
  large : 20 ≤ S
  kernel : exp (-S) ≤ weight M β
  support : 2 ≤ β^4 * radius M β S
  volume : exp (-(S/8)) ≤ (localHaar M (width β)).real Set.univ

def Reading (β S : ℝ) (I : Laws M) :=
  ∀ V : Field M, ‖∫ z in hits V (width β), I.a z ∂prior M‖ ≤ exp (S/8) * ‖I.trace‖

theorem average (f : Ready M β S) (e : Reading β S I) :
    Tests (localHaar M (width β)) I.a (exp (S/4)*‖I.trace‖) := by
  intro x y
  have p : MeasurePreserving (fun z => x*z*y) (prior M) (prior M) := fixed_frame _ _
  refine ⟨(p.integrable_comp_of_integrable I.ia).restrict,?_⟩
  rw [local_integral]
  refine (e (x*y)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left f.volume
    (by positivity : 0 ≤ exp (S/4)*‖I.trace‖)))
  rw [mul_right_comm, ← Real.exp_add, show S/4 + -(S/8) = S/8 by ring]

theorem measured {J : Laws (fine l M)} (f : Ready M β S) (p : 0 ≤ β)
    (e : Reading β S (J.out (Cut.whole l M) p)) :
    (J.out (Cut.whole l M) p).mass ≤
      (2^order S-1) * (exp (S/4)*‖(J.out (Cut.whole l M) p).trace‖) +
      exp (2-3*S) * J.mass := by
  have b := zero_lt_one.trans_le ((show (1:ℝ) ≤ 20 by norm_num).trans f.large)
  have a := (average f e).recover ((exp_pos _).trans_le f.volume)
    (small (pow_pos f.pos 4) f.support) (order S)
    (b:=exp (2-3*S)*J.mass) (by
      intro L hL t V
      have y := push_difference p (radius_pos M p b.le) J.ia L t V
      rw [hL] at y
      exact y.trans (mul_le_mul_of_nonneg_right (cost p b.le f.kernel)
        (integral_nonneg fun _ => norm_nonneg _)))
  let U := J.out (Cut.whole l M) p
  exact (integral_mono U.ia.norm (integrable_const _) a).trans_eq
    (by simp)

#print axioms measured

end Probe
end YMCS.Level.PureGuard
