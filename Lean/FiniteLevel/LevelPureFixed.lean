import LevelPureBudget
/-!
# Front propagation at any fixed depth before choosing level or mesh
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

theorem fixed (l : ℕ+) (hr : 0 < r) (n : ℕ) (hq : 0 < q) :
    ∃ x : ℝ, 0 < x ∧ x ≤ q ∧ ∀ {M : Shape} {β y : ℝ} {J : Laws M}
      {P : Plan l 1} {a δ p w s b d : ℝ} {k : ℤ}
      {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M},
      History P a δ p w s r k n M β C A G J b d →
      Quiet l x y n M β → Budget l n M β k q x y J := by
  induction n generalizing q with
  | zero =>
    refine ⟨q,hq,le_rfl,?_⟩
    intro M β y J P a δ p w s b d k C A G h _
    cases h with
    | bare M hb route =>
      simp only [Budget,origin,Thermal.grid,observed,pow_zero,one_mul,sub_self,norm_zero,zero_add,
        Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    obtain ⟨u,pos,uq,ur,fee⟩ := Noise.lower l hq hr
    obtain ⟨x,hx,xu,g⟩ := ih pos
    refine ⟨x,hx,xu.trans uq.le,?_⟩
    intro N β y J P a δ p w s b d k C A G h quiet
    cases h with
    | @step M γ C A n G F I b d old B route E W core fiber fit guard hb =>
      have e : (l.val:ℝ) * (γ/l.val) = γ := mul_div_cancel₀ γ (by exact_mod_cast l.ne_zero)
      rw [Quiet,e] at quiet
      exact (g old quiet.2).advance old.source.1 guard xu ur.le fee.le hb quiet.1

#print axioms fixed

end YMCS.Level.PureGuard
