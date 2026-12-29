import NoiseLeaf

/-!
# Compose a link polynomial with the regulator's convergent matrix series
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


lemma LinkPoly.locality (p : LinkPoly T R b f) : UsesLinks T f := by
  intro U V h
  induction p with
  | constant => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | link t i j _ x => simp only [entryAt,h _ t,x]
  | lift _ _ y => exact y

lemma LinkPoly.series (p : LinkPoly T R b f) (q : 0 ≤ R)
    (L : Site M × Axis → Two (AbsoluteSeries.A J)) (w : ∀ e ∈ T, ∀ i j, ‖L e i j‖ ≤ R) :
    ∃ X : AbsoluteSeries.A J, ‖X‖ ≤ b ∧ ∀ v : Value J, ∀ U : Field M,
      (∀ e ∈ T, MeanSeries.read v (L e) = (U e).val) → evaluate v X = f U := by
  induction p with
  | constant z =>
    refine ⟨atom 0 z,(norm_atom ..).le,fun v U _ => ?_⟩
    change Evaluation.test v _ = _
    rw [basis_eval,v.zero,one_mul]
  | add _ _ a b =>
    obtain ⟨x,c,d⟩ := a
    obtain ⟨y,u,t⟩ := b
    exact ⟨x+y,(norm_add_le ..).trans (add_le_add c u),fun v U h => by
      rw [map_add,d v U h,t v U h]⟩
  | @link e h i j c F a b =>
    obtain ⟨x,u,t⟩ := b
    refine ⟨L e i j*x,(norm_mul_le ..).trans
      (mul_le_mul (w e h i j) u (norm_nonneg _) q),fun v U r => ?_⟩
    rw [map_mul,t _ U r]
    exact congrArg (· * F U) (congrArg (fun B : Block => B i j) (r e h))
  | lift _ y t =>
    obtain ⟨x,u,e⟩ := t
    exact ⟨x,u.trans y,e⟩

lemma near_link {B : Two (AbsoluteSeries.A J)} {a : ℝ} (p : Near B a) (h : a ≤ 1) (i j : Color) :
    ‖B i j‖ ≤ 2 := by
  have q : ‖(1:Two (AbsoluteSeries.A J)) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> simp
  have t := (norm_le_norm_sub_add (B i j) ((1:Two (AbsoluteSeries.A J)) i j)).trans (add_le_add (p i j) q)
  linarith only [h,t]

def onPrediction (l : ℕ+) (φ : Placement Γ (Cells.fine l M)) (ρ : ℝ)
    (f : Field M → ℂ) (u : Γ → ℝ) :=
  f (Vacuum.predict l M (linksOf (angles φ ρ u)))

lemma link_prediction (l : ℕ+) (φ : Placement Γ (Cells.fine l M))
    (h : 0 ≤ ρ) (t : l.val*ρ ≤ 1/6656) (a : LinkPoly T 2 b f) :
    ∃ X : Series Γ, ‖X‖ ≤ b ∧ ∀ (u : Γ → ℝ) (v : ∀ i, |u i| ≤ 1),
      evaluate (unitPoint u v) X = onPrediction l φ ρ f u := by
  obtain ⟨L,y,e⟩ := angle_prediction l M φ h t
  obtain ⟨X,p,q⟩ := a.series (by norm_num) L
    (fun i _ => near_link (y i) (by linarith only [t]))
  exact ⟨X,p,fun u v => q _ _ (fun i _ => e u v i)⟩

#print axioms LinkPoly.locality
#print axioms LinkPoly.series
#print axioms near_link
#print axioms link_prediction

end YMCS.Marked.XJ.Match.Compatible
