import TileStrips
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


/-- No lower bound on a period. Count repeats in the lifted rectangle. -/
theorem rectangle (h : ∀ e, op.d (F e) 1 ≤ a)
    (p : ∀ b < n, ∀ l < m,
      op.d (face F (x+b • d M i+l • d M j) i j) 1 ≤ r)
    (c : Axis) :
    PairBound c (elbow F x i n j m) (elbow F x j m i n)
      (ray n i (ray m j (fun y => sinPart (face F y i j) c)) x)
      ((n+(m:ℝ))*a) (n*(m*r)) := by
  refine strips h _ ?_
  rintro b hb y rfl
  let f : Site M → ℝ := fun y => sinPart (face F y i j) c
  have w : PairBound c (elbow F (x+b • d M i) j m i 1)
      (elbow F (x+b • d M i) i 1 j m)
      (ray m j (-f) (x+b • d M i)) ((m+(1:ℕ):ℝ)*a) (m*r) := by
    refine strips h _ ?_
    rintro u hu y rfl
    simpa only [Nat.cast_one,Pi.neg_apply,f] using (elementary h (p b hb u hu) c).swap
  simpa only [Nat.cast_one,add_comm (m:ℝ) 1,map_neg,Pi.neg_apply,neg_neg] using w.swap

lemma end_segment (F : Field M) (x : Site M) (i : Axis) (n : ℕ) :
    (Torus.links F).endAt x (segment i n) = x+n • d M i :=
  congrArg (x+·) (YMCS.TreeQuotient.length (d M) i n)

lemma elbow_path (F : Field M) (x : Site M) (i j : Axis) (n m : ℕ) :
    elbow F x i n j m = (Torus.links F).along x (segment i n ++ segment j m) := by
  rw [Links.join,end_segment]
  rfl

end
end YMCS.Torus.Squares
