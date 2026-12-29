import FluxAxes

/-!
# Passing a simultaneous link split to the required representative and row form
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial
variable {A : Links (fine l M) (Row M)} {V : Finset Axis}
open Marked.XJ.Match.Compatible.LocalLift
open Torus.Vacuum.Slice.Continuation.Combined.Axial (Setup)
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {Z : ℝ}

def Decomposed (B : Branch l M β τ F) (r Z : ℝ) :=
  ∃ P S, Representative B P S r (Z * (1+faceStart r)/l.val) ∧
    ∀ x i e, Split r x (S (x,i) e) (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹ * Z)

lemma install (hr : 0 ≤ r)
    (f : ∀ e : Axis, ∃ g, (∀ y, g (Cells.start l y) = 0) ∧
      ∀ x i, Split r x (turn (fieldAt B e) g x i) (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹ * Z)) :
    Decomposed B r Z := by
  choose p z g using f
  refine ⟨fun x e => p e x,fun i e => turn (fieldAt B e) (p e) i.1 i.2,
    ⟨fun y e => z e y,?_,?_⟩,fun x i e => g e x i⟩
  · intro i e
    exact ((g e i.1 i.2).bound hr).trans_eq (by ring)
  intro i e u
  rw [← evaluate_raw B i.1 i.2 e u]
  simp only [Assembly.Smoothing.MatrixData.pairing,turn,Pi.add_apply,Pi.sub_apply,sub_mul,add_mul,
    sum_sub_distrib,sum_add_distrib]
  rfl

lemma price_parent {I : Type} [Fintype I] (hr : p.s₂.r ≤ r)
    (f : I → Site M) (d : I → ℝ) (h : carries r l x f d ≤ Z) :
    rent p (parent l M x) f d ≤ Real.exp (r*3)*Z := by
  refine (parent_sum p hr x f d).trans ?_
  have hn : 0 ≤ carries r l x f d := sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith : p.s₂.r*3 ≤ r*3)) h hn (Real.exp_pos _).le

theorem pass_links {S : EdgeRows l M} (hr : p.s₂.r ≤ r)
    (h : ∀ x i e, Split r x (S (x,i) e) (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹ * Z)) :
    LinkForm p (transposeRows S) (Real.exp (r*3)*Z + Real.exp (r*3)*Z) := by
  intro x i e
  have g := (h x i e).scale (l.val:ℝ)
  rw [abs_of_pos (by positivity : 0 < (l.val:ℝ)),mul_inv_cancel₀ (by positivity),
    mul_inv_cancel_left₀ (by positivity)] at g
  obtain ⟨d,w,a,b,c,t⟩ := g
  rw [← priced_row] at b
  refine ⟨d,w,a,add_le_add (price_parent hr _ _ b) (price_parent hr _ _ c),?_⟩
  intro v
  simpa only [transposeRows,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply]
    using congrFun t.symm v

#print axioms install
#print axioms price_parent
#print axioms pass_links

end YMCS.Descent.Flux
