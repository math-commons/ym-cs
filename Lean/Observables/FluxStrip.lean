import FluxAction

/-!
# Control of signed strips and detours without leading link contributions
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

def Bending (r b : ℝ) (A : Links (fine l M) (Row M)) :=
  ∀ x i j, Split r x (curl A x i j) 0 b

lemma from_faces (h : Extension B r D) (e : Axis) :
    Bending r (D * Ward.Path.ratio l * Ward.Path.ratio l) (fieldAt B e) := by
  intro x i j
  obtain ⟨w,f,p⟩ := h (((x,i),e),j)
  change Split r x (diff (unrotated B) (((x,i),e),j)) _ _
  rw [f]
  refine Split.mono ?_ le_rfl p
  unfold carries
  refine many _ _ _ fun z _ => ?_
  simpa only [mul_zero,feet,AnalyticHistory.tail] using (atom r x z).scale (w z)

lemma strip_sum (h : Bending r b A) (hr : 0 ≤ r) (o y : Site (fine l M)) (i j : Axis)
    (n : ℕ) (e : n ≤ l.val)
    (g : ∀ k < n, dist (scaledSite l o) (scaledSite l (go y i k)) ≤ c) :
    Split r o (slab y i j n A) 0 (l.val*(Real.exp (r*c)*b)) := by
  have u := (h 0 0 0).nn
  have t := uniform_sum (range n) (fun k => curl A (go y i k) i j)
    (fun k m => (h _ i j).shift hr (g k (mem_range.mp m)))
  rw [card_range] at t
  exact t.mono le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity))

lemma along (h : Bending r b A) (hr : 0 ≤ r) (o x : Site (fine l M)) (i : Axis)
    (w : TreeQuotient.Word Axis)
    (e : dist (scaledSite l o) (scaledSite l x) + w.length*(1/l.val) ≤ 6) :
    Split r o (detour x i A w) 0 (w.length * (l.val*(Real.exp (r*7)*b))) := by
  induction w generalizing x with
  | nil =>
    simpa [detour,TreeQuotient.offset,route] using blank r o
  | cons a w ih =>
    rw [split_path,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
    have z := hop_bound x a
    have q := (dist_triangle (scaledSite l o) _ _).trans (add_le_add le_rfl z.1)
    have p := (dist_triangle (scaledSite l o) _ _).trans (add_le_add le_rfl z.2)
    have t : dist (scaledSite l o) (scaledSite l (base x a)) ≤ 6 := by
      linarith only [p,e,show (0:ℝ) ≤ w.length*(1/l.val) by positivity]
    have u := strip_sum (c:=7) h hr o (base x a) i a.1 l.val le_rfl (fun k d =>
      (dist_triangle _ _ _).trans ((add_le_add t (Axial.axis_dist _ i k d.le)).trans
        (by norm_num : (6:ℝ)+1 ≤ 7)))
    have v := ih (x+hop (l:=l) (M:=M) a) (by linarith only [q,e])
    split
    · simpa only [zero_add] using v.add u
    simpa only [zero_add] using v.add u.neg

#print axioms from_faces
#print axioms strip_sum
#print axioms along

end YMCS.Descent.Flux
