import LiftCorner

/-!
# The two inputs at a single anchor and on one analytic cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}

open YMCS.Torus.Cells YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries YMCS.AbsoluteComposition
open YMCS.SpatialCost YMCS.RowSubstitution
variable {J Γ Λ : Type} [AddCommMonoid J] {l : ℕ+} {ρ r : ℝ}

open YMCS.Torus.Vacuum.Slice (Scaled scaledSite unit_step)
variable {x : Site M}

variable {n : ℕ} {A : Locations n} {P : Fin n → Label} {F τ : ℝ}
open Torus.Rigid Cyclic Stencil Replicas Refinement SiteRegularity


theorem average_word :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ (M : Shape) (x : Site M) (p : Label),
      LinkPoly (nearLinks x) 2 C (averaged s (fun W => Y 1 W x p)) := by
  obtain ⟨C,e,h⟩ := clover_noise
  refine ⟨C*2^8 + 128*2^8,by positivity,fun s a M x p => ?_⟩
  have t := (h s a 2 (by norm_num) M x p).add (clover_word x p (by norm_num))
  simp only [sub_add_cancel] at t
  exact t.lift (add_le_add_left (div_le_self (by positivity) a) _)

lemma price_scale (l : ℕ+) (F : ℝ) : ‖price F‖ ≤ ‖price (l.val*F)‖ := by
  have t : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  have h : price (l.val*F) = (l.val:ℂ)^4 * price F := by
    simp only [price,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  rw [h,norm_mul,norm_pow,Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ t)

theorem cell_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ+) (M : Shape) (n : ℕ) (A : Locations n)
      (P : Fin n → Label) (F τ : ℝ), 1 ≤ F/τ →
      ∀ (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M),
      (∀ e j, q (φ e j) = scaledSite l e.1) →
      ∀ ρ : ℝ, 0 ≤ ρ → l.val*ρ ≤ 1/6656 →
      ∀ i : Fin n, InCell φ q ρ (address M A i) (‖price (l.val*F)‖*(128*2^8))
          (fineInput l M A P F i) ∧
        InCell φ q ρ (address M A i) (‖price (l.val*F)‖*C)
          (coarseInput l τ M A P F i) := by
  obtain ⟨C,e,h⟩ := average_word
  refine ⟨C,e,fun l M n A P F τ a φ q k ρ b t i => ?_⟩
  have v : InCell φ q ρ (address M A i) (128*2^8) (fieldAt (Cells.fine l M) A P i) :=
    local_fine l M A P i φ q k b t
  have w : InCell φ q ρ (address M A i) C (smoothed l M (max (F/τ) 0) A P i) :=
    local_prediction l φ q k b t
      (h _ (a.trans (le_max_left _ _)) M (address M A i) (P i))
  exact ⟨v.scale _,(w.scale _).weaken (mul_le_mul_of_nonneg_right (price_scale l F) e.le)⟩

theorem insertion_cell :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ+) (M : Shape) (n : ℕ) (A : Locations n)
      (P : Fin n → Label) (F τ : ℝ), 1 ≤ F/τ →
      ∀ (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M),
      (∀ e j, q (φ e j) = scaledSite l e.1) →
      ∀ ρ : ℝ, 0 ≤ ρ → l.val*ρ ≤ 1/6656 →
      ∀ i j : Fin n, InCell φ q ρ (address M A j) (‖price (l.val*F)‖*C)
          (insertion l τ M A P F i j) := by
  obtain ⟨C,v,h⟩ := cell_inputs (Γ:=Γ)
  refine ⟨128*2^8+C,by positivity,fun l M n A P F τ a φ q k ρ b t i j => ?_⟩
  obtain ⟨u,w⟩ := h l M n A P F τ a φ q k ρ b t j
  rw [mul_add]
  unfold insertion switched
  rcases lt_trichotomy j i with z|z|z
  · simp only [if_pos z]
    apply u.weaken
    exact le_add_of_nonneg_right (by positivity)
  · simp only [z,lt_self_iff_false,ite_false,ite_true]
    subst j
    exact u.sub w
  · simp only [if_neg z.not_gt,if_neg z.ne']
    apply w.weaken
    exact le_add_of_nonneg_left (by positivity)

lemma InCell.row (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M)
    {u : Field (Cells.fine l M) → ℂ} (p : InCell φ q ρ x b u)
    (r₀ : 0 ≤ r) (a : Λ → Scaled l M) :
    ∃ X : Series Γ, ‖X‖ ≤ b ∧ ∀ (L : Γ → Series Λ),
      (∀ i, cost (w a r₀ {q i}) (L i) ≤ 1) →
      cost (w a r₀ {scaledSite l (start l x)})
        (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) ≤ exp (r*32) * b ∧
      (∀ (v : Value (Λ →₀ ℕ)) (z : Γ → ℝ), (∀ i, |z i| ≤ 1) →
        (∀ i, evaluate v (L i) = (z i:ℂ)) →
        evaluate v (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) = onLinks φ ρ u z) ∧
      ∀ (D : Γ → Series Λ) (ε : ℝ), 0 ≤ ε →
        (∀ i, cost (w a r₀ {q i}) (D i) ≤ 1/2) →
        (∀ i, cost (w a r₀ {q i}) (D i - L i) ≤ ε) →
        cost (w a r₀ {scaledSite l (start l x)})
          (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X D -
           AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) ≤ exp (r*32) * b * (2*ε) := by
  obtain ⟨X,y,h⟩ := p
  refine ⟨X,y,fun L e => ?_⟩
  simpa only [show (2:ℝ)*16 = 32 by norm_num] using
    local_row a r₀ (show (0:ℝ) ≤ 16 by norm_num) y h e

#print axioms average_word
#print axioms price_scale
#print axioms cell_inputs
#print axioms insertion_cell
#print axioms InCell.row

end YMCS.Marked.XJ.Match.Compatible
