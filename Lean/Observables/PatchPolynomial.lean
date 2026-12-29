import PatchTangent

/-!
# A uniform analytic bound for the actual nonlinear plaquette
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


lemma face_word (p : Setup l τ k) (x : Site M) (i j a : Axis) :
    LinkPoly (nearLinks x) 2 (p.t⁻¹*128+p.t⁻¹*128) (faceRead p x i j a) := by
  have u : PathPoly (nearLinks x) 2 128 (fun U => Torus.face U x i j) := by
    have t := leaf_poly x i j false false (by norm_num : (0:ℝ) ≤ 2)
    norm_num [Torus.leaf,Torus.path,Torus.back] at t
    exact t
  have d : ‖phase a/(p.t:ℂ)‖ = p.t⁻¹ := by
    unfold phase
    split <;> simp [abs_of_pos p.pos]
  have e : ‖secondPhase a/(p.t:ℂ)‖ = p.t⁻¹ := by
    unfold secondPhase
    split
    · exact d
    rw [neg_div,norm_neg,d]
  have v := ((u 0 (selectCol a)).scale (phase a / p.t)).add
    ((u 1 (1 - selectCol a)).scale (secondPhase a / p.t))
  rw [d,e] at v
  exact v

def faceFee (p : Setup l τ k) := Real.exp (p.s₂.r*(2*3))*(p.t⁻¹*128+p.t⁻¹*128)

lemma face_series (h : Narrow l p.t) (x : Site M) (i j a : Axis) :
    ∃ X, cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) X ≤ faceFee p ∧
      FieldSeries p.t p.c (faceRead p x i j a) X := by
  have v := (le_mul_of_one_le_left (half_pos p.pos).le
    (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val)).trans h
  have e := face_word p x i j a
  let φ := anglePlace M
  have bound : ∀ e j k, ‖positive φ (p.t/2) e j k‖ ≤ 2 := fun e =>
    near_link (exp_near _ (gen_bound (φ e) (half_pos p.pos).le) (by linarith only [v]))
      (by linarith only [v])
  obtain ⟨X,b,r⟩ := e.series (by norm_num) (positive φ (p.t/2)) (fun e _ => bound e)
  let q : AngleSlot M → _ := locate ∘ AnalyticHistory.tail
  have g : AbsoluteComposition.Local X q (locate x) 3
      (onLinks φ (p.t/2) (faceRead p x i j a)) := by
    refine ⟨fun u hu => r _ _ (fun e _ => positive_read φ _ u hu e),fun u w t => ?_⟩
    apply e.locality
    intro m y
    apply MeanSeries.agree
    intro c
    exact t (φ m c) (mem_filter.mp y).2
  have idrows (i : AngleSlot M) : cost (w q p.s₂.disk.data.pos.le {q i})
      (MeanSeries.letter i 1) ≤ 1 := by
    rw [MeanSeries.letter,atomCost]
    simp [RowSubstitution.w,Finsupp.support_single]
  obtain ⟨u,y,_⟩ := local_row q p.s₂.disk.data.pos.le (by norm_num) b g idrows
  exact ⟨_,u,fun a _ t => y _ _ t (fun i => by rw [letter_eval,mul_one])⟩

#print axioms face_word
#print axioms face_series

end YMCS.Marked.XJ.Match.Compatible.LocalLift
