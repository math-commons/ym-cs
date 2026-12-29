import LinearSum

/-!
# The actual dilation grid and the terminal spatial norm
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

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}

open YMCS.Ward.Curvature
variable {K₀ : ℝ}


abbrev Atlas (l : ℕ+) (N : Shape) :=
  ∀ i, Axis → Links (Cells.fine (dilation l i) N) (Series (AngleSlot N))

def atlasStage (l : ℕ+) (N : Shape) (X : Atlas l N) (i : ℕ) :
    ClassicalLift.Stage (AngleSlot N) where
  M := Cells.fine (dilation l i) N
  b := (dilation l i).val
  big := by exact_mod_cast (dilation l i).pos
  side j := by
    let m := dilation l i
    change 1 ≤ (((m.val * (N j).val : ℕ):ℝ) * (m.val:ℝ)⁻¹)
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_mul_of_pos_right m.val (N j).pos
  p := markCorner (dilation l i) N
  A := X i

lemma atlas_scale (l : ℕ+) (N : Shape) (X : Atlas l N) (i : ℕ) :
    (atlasStage l N X i).b = (l.val:ℝ)^i := by
  simp [atlasStage,dilation]

lemma depth_save (h : 4 ≤ l.val) (i : ℕ) : i * stepSize l i ≤ 1 := by
  have g : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
  have t := step_limit h i
  refine (mul_le_mul g t (step_pos _ _).le (by positivity)).trans ?_
  rw [← mul_pow]
  norm_num

lemma save (h : 4 ≤ l.val) {X Y Z : ℝ} (x : 0 ≤ X) (y : 0 ≤ Y)
    (b : ((l.val:ℝ)^d₁)^3*Z ≤ X + d₁*Y) :
    Z ≤ (X+Y)*stepSize l d₁^5 := by
  have z := step_pos l d₁
  have w : Z ≤ (X+d₁*Y) * stepSize l d₁^6 := by
    rw [show stepSize l d₁^6 = (stepSize l d₁^2)^3 by ring,step_sq,inv_pow,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact b
  refine w.trans ?_
  rw [show stepSize l d₁^6 = stepSize l d₁*stepSize l d₁^5 by ring,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,mul_comm (d₁:ℝ) Y,mul_assoc]
  exact add_le_add (mul_le_of_le_one_right x (step_le l d₁))
    (mul_le_of_le_one_right y (depth_save h d₁))

#print axioms atlas_scale
#print axioms depth_save
#print axioms save

end YMCS.Marked.XJ.Match.Compatible.LocalLift
