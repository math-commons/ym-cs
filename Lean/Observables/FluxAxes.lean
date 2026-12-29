import FluxInterp

/-!
# A single corner-preserving gauge on all three axes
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

lemma all_axes (hr : 0 ≤ r) (g : Bending r b A)
    (f : ReadyAt ∅ A r a c) (V : Finset Axis) :
    ∃ p, (∀ y, p (Cells.start l y) = 0) ∧
      ReadyAt V (turn A p) r a (costAt l r c b V.card) := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => rfl,?_⟩
    have z : turn A 0 = A := by funext x i; simp [turn]
    rw [z,card_empty,costAt]
    exact f
  | @insert i V e ih =>
    obtain ⟨p,q,h⟩ := ih
    have w : Bending r b (turn A p) := by
      intro x j k
      rw [Axial.same_curl]
      exact g _ _ _
    refine ⟨p+gaugeAt i (turn A p),?_,?_⟩
    · intro y
      rw [Pi.add_apply,q,Axial.fixed _ _ _ (root_at y i),zero_add]
    rw [← Axial.combine,card_insert_of_notMem e,costAt]
    exact advance hr i w h e

def initialFee (r c D : ℝ) := costAt 1 r c D 3

lemma fee_scale (l : ℕ+) (r c D : ℝ) (n : ℕ) :
    costAt l r ((l.val:ℝ)⁻¹*c) (D * Ward.Path.ratio l * Ward.Path.ratio l) n =
      (l.val:ℝ)⁻¹ * costAt 1 r c D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [costAt,costAt,Axial.price,Axial.price,ih,Axial.extra,Axial.extra,Ward.Path.ratio]
    norm_num
    field_simp

theorem interpolate (hr : 0 ≤ r) (g : Bending r (D * Ward.Path.ratio l * Ward.Path.ratio l) A)
    (f : ∀ y j, Split r (Cells.start l y) (Axial.avg (Cells.start l y) j A)
      (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹*c)) :
    ∃ p, (∀ y, p (Cells.start l y) = 0) ∧
      ∀ x i, Split r x (turn A p x i) (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹ * initialFee r c D) := by
  have t : ReadyAt ∅ A r (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹*c) := by
    intro x e j
    have w : Root l M x := fun i => e i (by simp)
    refine ⟨by simp,fun _ => ?_⟩
    simpa only [corner_of_root w] using f (parent l M x) j
  obtain ⟨p,q,z⟩ := all_axes hr g t univ
  refine ⟨p,q,fun x i => ?_⟩
  simpa only [card_univ,Axis,Fintype.card_fin,fee_scale,initialFee] using
    (z x (by intro j e; simp at e) i).1 (mem_univ i)

#print axioms all_axes
#print axioms fee_scale
#print axioms interpolate

end YMCS.Descent.Flux
