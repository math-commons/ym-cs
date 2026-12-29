import PatchAngles

/-!
# Reading a telescoped first difference on the periodic grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}

variable {E : Angles R G}

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}


open YMCS.Torus.Prediction

lemma eval_leg (A : Links M (Series (AngleSlot N))) (v : Value (AngleSlot N →₀ ℕ))
    (f : Site M → ℂ) (h : ∀ x j, evaluate v (A x j) = f (x + Prediction.d M j) - f x)
    (x : Site M) (j : Axis) (n : ℤ) :
    evaluate v (leg A x j n) = f (walk x j n) - f x := by
  have g (n) : leg A x j (n+1) = leg A x j n + A (walk x j n) j :=
    Ward.Path.step _ _
  induction n using Int.induction_on with
  | zero => simp [leg,Ward.Path.start,Ward.Path.here]
  | succ m ih => rw [g,map_add,h,ih,Ward.Path.next];abel
  | pred m ih =>
    have e := g (-(m:ℤ)-1)
    rw [sub_add_cancel] at e
    have u := Ward.Path.next x j (-(m:ℤ)-1)
    rw [sub_add_cancel] at u
    rw [e,map_add,h,← u] at ih
    linear_combination ih

lemma eval_gauge (A : Links M (Series (AngleSlot N))) (v : Value (AngleSlot N →₀ ℕ))
    (f : Site M → ℂ) (h : ∀ x j, evaluate v (A x j) = f (x + Prediction.d M j) - f x)
    (x y : Site M) : evaluate v (gauge x y A) = f y - f x := by
  rw [Ward.Path.gauge,map_add,map_add,eval_leg A v f h,eval_leg A v f h,eval_leg A v f h,Ward.Path.finish]
  unfold Ward.Path.second Ward.Path.first
  abel

theorem difference_read (x y : Site M) (f : Site M → Field N → ℂ)
    (ω : Weight (AngleSlot N →₀ ℕ)) (c : 0 ≤ C₀)
    (A : Links M (Series (AngleSlot N)))
    (e : ∀ x j, FieldSeries p.t p.c (fun U => f (x + Prediction.d M j) U - f x U) (A x j))
    (b : sees y x ω A locate C₀) :
    ∃ X, cost ω X ≤ 3*(dist (locate x) (locate y)+1)*C₀ ∧
      FieldSeries p.t p.c (fun U => f y U - f x U) X := by
  refine ⟨-(gauge y x A),?_,fun u v h => ?_⟩
  · rw [Ward.Path.neg]
    exact Ward.Path.full (actualGrid M) y x ω A c b x (le_add_of_nonneg_right zero_le_one)
  rw [map_neg,eval_gauge A _ (fun z => f z (expPoint p.t u)) (fun x j => e x j u v h),neg_sub]

#print axioms eval_leg
#print axioms eval_gauge
#print axioms difference_read

end YMCS.Marked.XJ.Match.Compatible.LocalLift
