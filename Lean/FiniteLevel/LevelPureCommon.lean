import LevelPureDiagonal
/-!
# Unbounded ultraviolet comparisons on the same even levels as the Wilson products
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

variable {P : Plan l 1} {z d : ℝ} {H b : ℕ}

def Common (P : Plan l 1) (a δ p w s r : ℝ) (H b : ℕ) (z q d : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Ready g (s/2) σ ∧ Estimates P a δ p w s r σ g.scheme k H ∧
        MovingStop P a δ p w s r g.scheme k ∧
        Repairs g.scheme l k b z q d (8*σ) a r ∧
        Patch.Pays g.scheme l k b z q d (8*σ) r ∧ Matched g

theorem Levels.common (f : Band P a δ p w m s r) (hl : 32 ≤ l.val)
    (u : Levels P a δ p w s r H b z q d) :
    Common P a δ p w s r H b z q d := by
  obtain ⟨σ₀,θ₀,i,j,c⟩ := u
  refine ⟨σ₀,min θ₀ (1/π),i,lt_min j (by positivity),?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  obtain ⟨a₀,b₀⟩ := le_min_iff.mp t₀
  have v := (le_div_iff₀' Real.pi_pos).mp b₀
  apply ((c σ hs s₀ θ ht a₀ D hD).and_eventually (high (max 4 m) hD ht)).mono
  rintro k ⟨⟨g,hg,est,rest⟩,height⟩
  exact ⟨g,hg,est,f.diagonal g v hl hg.1 height,rest⟩

theorem fixed_level :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ upper, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
          ∃ p w m e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
            ∃ r, Band P a δ p w m s r ∧
              ∀ (H b : ℕ) (z q d : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ d →
                Common P a δ p w s r H b z q d := by
  obtain ⟨L,v⟩ := together
  refine ⟨L,?_⟩
  intro l o hl t
  obtain ⟨P,c⟩ := v l o hl t
  refine ⟨P,?_⟩
  intro a ha
  obtain ⟨upper,hu,f⟩ := c a ha
  refine ⟨upper,hu,?_⟩
  intro δ i j
  obtain ⟨p,w,m,e,he,u⟩ := f δ i j
  refine ⟨p,w,m,e,he,?_⟩
  intro s x y
  obtain ⟨r,b,g⟩ := u s x y
  exact ⟨r,b,fun H N z q d h₁ h₂ h₃ h₄ =>
    Levels.common b hl (g H N z q d h₁ h₂ h₃ h₄)⟩

#print axioms Levels.common
#print axioms fixed_level

end YMCS.Level.PureGuard
