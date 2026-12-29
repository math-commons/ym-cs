import NoiseSeries

/-!
# Uniform control after actual angle substitution at a single output anchor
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


lemma corner_distance (l : ℕ+) (x y : Site M) :
    dist (scaledSite l (start l x)) (scaledSite l (start l y)) = dist (locate x) (locate y) := by
  rw [scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div]
  have e := (YMCS.Ward.Path.isometry l M).dist_eq (locate x) (locate y)
  rw [YMCS.Ward.Path.corner,YMCS.Ward.Path.corner,
     YMCS.Ward.Path.scaled (ratio_pos _).le] at e
  exact e

lemma local_prediction (l : ℕ+) (φ : Placement Γ (Cells.fine l M))
    (q : Γ → Scaled l M) (k : ∀ e i, q (φ e i) = scaledSite l e.1)
    (h : 0 ≤ ρ) (t : l.val*ρ ≤ 1/6656) (a : LinkPoly (nearLinks x) 2 b f) :
    ∃ X : Series Γ, ‖X‖ ≤ b ∧
      Local X q (scaledSite l (start l x)) 16 (onPrediction l φ ρ f) := by
  obtain ⟨X,p,d⟩ := link_prediction l φ h t a
  refine ⟨X,p,d,fun u v z => ?_⟩
  apply a.locality
  rintro ⟨y,i⟩ o
  refine predict_local (scaledSite (M:=M) l) unit_step y ?_ i
  intro Y j c
  have g : dist (scaledSite l (start l y)) (scaledSite l (start l x)) ≤ 3 := by
    rw [corner_distance]
    exact (mem_filter.mp o).2
  apply MeanSeries.agree
  intro m
  exact z _ (by
    rw [k]
    exact (dist_triangle _ (scaledSite l (start l y)) _).trans
      ((add_le_add c g).trans_eq (by norm_num)))

def correction (s : ℝ) (x : Site M) (p : Label) (V : Field M) :=
  averaged s (fun W => Y 1 W x p) V - Y 1 V x p

theorem correction_rows (l : ℕ+) (φ : Placement Γ (Cells.fine l M))
    (q : Γ → Scaled l M) (k : ∀ e i, q (φ e i) = scaledSite l e.1)
    (h : 0 ≤ ρ) (t : l.val*ρ ≤ 1/6656) (r₀ : 0 ≤ r)
    (a : Λ → Scaled l M) {B : ℝ} (u : LinkPoly (nearLinks x) 2 B f)
    (L : Γ → Series Λ) (e : ∀ i, cost (w a r₀ {q i}) (L i) ≤ 1) :
    ∃ X : Series Γ, ‖X‖ ≤ B ∧
      cost (w a r₀ {scaledSite l (start l x)})
        (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) ≤ exp (r*32) * B ∧
      (∀ (v : Value (Λ →₀ ℕ)) (z : Γ → ℝ), (∀ i, |z i| ≤ 1) →
        (∀ i, evaluate v (L i) = (z i:ℂ)) →
        evaluate v (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) = onPrediction l φ ρ f z) ∧
      ∀ (D : Γ → Series Λ) (ε : ℝ), 0 ≤ ε →
        (∀ i, cost (w a r₀ {q i}) (D i) ≤ 1/2) →
        (∀ i, cost (w a r₀ {q i}) (D i - L i) ≤ ε) →
        cost (w a r₀ {scaledSite l (start l x)})
          (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X D -
           AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) ≤ exp (r*32) * B * (2*ε) := by
  obtain ⟨X,w,v⟩ := local_prediction l φ q k h t u
  refine ⟨X,w,?_⟩
  simpa only [show (2:ℝ)*16 = 32 by norm_num] using
    local_row a r₀ (show (0:ℝ) ≤ 16 by norm_num) w v e

theorem noise_rows :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ+) (M : Shape) (x : Site M) (p : Label)
      (s : ℝ), 1 ≤ s → ∀ (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M),
      (∀ e i, q (φ e i) = scaledSite l e.1) →
      ∀ ρ : ℝ, 0 ≤ ρ → l.val*ρ ≤ 1/6656 →
      ∀ r : ℝ, ∀ r₀ : 0 ≤ r, ∀ a : Λ → Scaled l M,
        ∃ X : Series Γ, ‖X‖ ≤ C/s ∧
          Local X q (scaledSite l (start l x)) 16
            (onPrediction l φ ρ (correction s x p)) ∧
          ∀ L : Γ → Series Λ, (∀ i, cost (w a r₀ {q i}) (L i) ≤ 1) →
            cost (w a r₀ {scaledSite l (start l x)})
              (AbsoluteComposition.place q (scaledSite l (start l x)) 16 X L) ≤
                exp (r*32) * C/s := by
  obtain ⟨C,v,h⟩ := clover_noise
  refine ⟨C*2^8,by positivity,?_⟩
  intro l M x p s hs φ q g ρ hr t r r₀ a
  obtain ⟨X,y,d⟩ := local_prediction l φ q g hr t (h s hs 2 (by norm_num) M x p)
  refine ⟨X,y,d,fun L w => ?_⟩
  have e := (local_row a r₀ (show (0:ℝ) ≤ 16 by norm_num) y d w).1
  rwa [show (2:ℝ)*16 = 32 by norm_num,← mul_div_assoc] at e

#print axioms corner_distance
#print axioms local_prediction
#print axioms correction_rows
#print axioms noise_rows

end YMCS.Marked.XJ.Match.Compatible
