import TileOffset
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}


lemma reach_near (p : List Dir) (h : Torus.near F x n r)
    (w : p.length + m ≤ n) : Torus.near F ((Torus.links F).endAt x p) m r := by
  intro q q₀ i j
  have u := h (p++q) (by rw [List.length_append]; omega) i j
  simpa only [Links.endAt,List.map_append,List.sum_append,add_assoc] using u

lemma translated_near (h : Torus.near G (start k x) (17*k.val+2) r)
    (w : Seeds k) (i j : Axis) :
    ∀ b < k.val, ∀ l < k.val,
      op.d (face G (origin k w x+b • d _ i+l • d _ j) i j) 1 ≤ r := by
  intro b hb l hl
  have m := YMCS.MeanSeries.walk_length k w
  have y := reach_near (walks k w) h (m := 2*k.val+1) (by omega)
  rw [arrive] at y
  have u := reach_near (segment i b) y (m := k.val+1)
    (by simp only [YMCS.TreeQuotient.segment,List.length_replicate]; omega)
  rw [end_segment] at u
  have f := u (segment j l) (by simp only [YMCS.TreeQuotient.segment,List.length_replicate]; omega) i j
  rw [end_segment] at f
  exact f

lemma PairBound.close (y : PairBound c A B t a r) :
    |sinPart (A*B⁻¹) c - t| ≤ (a+a)*r := by
  have h := (y.times (PairBound.same c y.right).rev).err
  have w : sinPart 1 c = 0 := imag_one
  simpa only [mul_inv_cancel,w,neg_zero,sub_zero,add_zero] using h

def tileSample (G : Field (fine k M)) (x : Site M) (i j c : Axis) (w : Seeds k) :=
  ray k.val i (ray k.val j (fun y => sinPart (face G y i j) c)) (origin k w x)

theorem translated_error (h : ∀ e, op.d (G e) 1 ≤ a) (g : 0 ≤ a)
    (y : Torus.near G (start k x) (17*k.val+2) r) (i j c : Axis) (w : Seeds k) :
    |sinPart (face (oneSample G w) x i j) c - tileSample G x i j c w| ≤
      28*k.val*a * ((k.val:ℝ)^2*r) := by
  have u := rectangle h (translated_near y w i j) c
  have f := ((PairBound.same c (corner_distance G w x h g)).times u).times
    (PairBound.same c (corner_distance G w (step (step x i) j) h g)).rev
  rw [close_corner,one_corner,one_corner,steps x j i]
  have k₀ := f.close
  simp only [neg_zero,zero_add,add_zero] at k₀
  refine k₀.trans_eq ?_
  ring

end
end YMCS.Torus.Squares
