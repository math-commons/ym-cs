import PatchPolynomial

/-!
# A quadratic bound for the difference of the curl and the projected plaquette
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

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}

variable {V₂ : Views l N} {T₂ : Field N → Field (Cells.fine (dilation l d₁) N)}
variable {Y₂ : Field (Cells.fine (dilation l d₁) N) → ℝ}

open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation


lemma coordinate_cost (p : Setup l τ k) (x : Site M) (i a : Axis) :
    cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x)
      (MeanSeries.letter ((x,i),a) 1) ≤ 1 := by
  rw [MeanSeries.letter,atomCost]
  simp [siteCost,RowSubstitution.w,Finsupp.support_single,AnalyticHistory.tail]

lemma neighbor_cost (p : Setup l τ k) (x : Site M) (i j a : Axis) :
    cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x)
      (MeanSeries.letter ((x+Prediction.d _ i,j),a) 1) ≤ Real.exp p.s₂.r := by
  refine (moveCost _ _ _ (locate (x+Prediction.d _ i)) _).trans ?_
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (coordinate_cost p _ j a)).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right p.s₂.disk.data.pos.le (WilsonFree.step_len ..)))

lemma turn_series (h : SingleChart p.t) (x : Site M) (i j a : Axis) :
    ∃ X, cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) X ≤ curlPrice p ∧
      FieldSeries p.t p.c (turnEntry (selectAngles p) a x i j) X := by
  let Q : Links M (Series (AngleSlot M)) :=
    fun y k => MeanSeries.letter ((y,k),a) 1
  refine ⟨Ward.Path.curl Q x i j,?_,fun u v b => ?_⟩
  · unfold Ward.Path.curl
    refine (minus_cost _ _ _).trans ((add_le_add
      ((minus_cost _ _ _).trans (add_le_add
        ((addCost _ _ _).trans (add_le_add (coordinate_cost p x i a) (neighbor_cost p x i j a)))
        (neighbor_cost p x j i a))) (coordinate_cost p x j a)).trans_eq ?_)
    unfold curlPrice
    ring
  simp only [Ward.Path.curl,Q,map_sub,map_add,letter_eval,mul_one,turnEntry,angleEntry,
    select_on h u v]

def localFee (p : Setup l τ k) := curlPrice p + faceFee p

lemma fee_nonneg (p : Setup l τ k) : 0 ≤ localFee p := by
  have q := p.pos
  unfold localFee faceFee curlPrice
  positivity

theorem discrepancy_series (h : SingleChart p.t) (r : Narrow l p.t)
    (x : Site M) (i j a : Axis) :
    ∃ X, cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) X ≤ localFee p ∧
      FieldSeries p.t p.c (discrepancy p x i j a) X := by
  obtain ⟨X,u,b⟩ := turn_series h x i j a
  obtain ⟨Z,v,c⟩ := face_series r x i j a
  refine ⟨X-Z,(minus_cost _ _ _).trans (add_le_add u v),fun w t s => ?_⟩
  rw [map_sub,b w t s,c w t s]
  rfl

theorem StageRead.quadratic (w : StageRead p R₀ V₀)
    (h : SingleChart p.t) (r : Narrow l p.t)
    (x : Site R₀.M) (i j a : Axis) :
    ∃ Z, Gain R₀ p.s₂.disk.data.pos 2 (localFee p)
      (ClassicalLift.localWeight R₀ p.s₂.disk.data.pos x) Z ∧
    FieldSeries p.t p.c (fun U => turnEntry V₀ a x i j U - faceRead p x i j a (view p V₀ U)) Z := by
  obtain ⟨X,b,c⟩ := discrepancy_series h r x i j a
  apply Piece.link w
  refine ⟨discrepancy p x i j a,⟨x,X,1,zero_le_one,fun _ => (one_mul _).symm.le,?_,c⟩,
    discrepancy_zero h x i j a,discrepancy_slope h x i j a,False.elim,?_⟩
  · rw [one_mul];exact b
  intro U q
  simp only [discrepancy,turnEntry,angleEntry,view,select_on h _ (w.box U q)]

lemma endpoint (w : StageRead p R₀ V₀)
    (h : SingleChart p.t) (r : Narrow l p.t) (c : 0 ≤ C₀)
    (b : ClassicalLift.potential R₀ p.s₂.disk.data.pos C₀)
    (x : Site R₀.M) (i j a : Axis) :
    ∃ Z, cost (ClassicalLift.localWeight R₀ p.s₂.disk.data.pos x) Z ≤ localFee p*C₀^2 ∧
      FieldSeries p.t p.c (fun U => R₀.b^2 •
        (turnEntry V₀ a x i j U - faceRead p x i j a (view p V₀ U))) Z := by
  obtain ⟨Z,u,z⟩ := w.quadratic h r x i j a
  have t := zero_lt_one.trans_le R₀.big
  have s := u.bound (by positivity : 0 ≤ min 1 (C₀*R₀.b⁻¹)) (min_le_left ..) b
  refine ⟨_,?_,chart_scale z _⟩
  rw [scaleCost,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (min_le_right ..) 2) (fee_nonneg p))) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms coordinate_cost
#print axioms neighbor_cost
#print axioms turn_series
#print axioms fee_nonneg
#print axioms discrepancy_series
#print axioms StageRead.quadratic
#print axioms endpoint

end YMCS.Marked.XJ.Match.Compatible.LocalLift
