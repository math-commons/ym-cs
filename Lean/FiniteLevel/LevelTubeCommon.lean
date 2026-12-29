import LevelTubeLevels
/-!
# The real support hypothesis on the same levels as the observation and thermal tests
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}

theorem returned :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
            ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
              ∃ p w r m, Choice P a h s δ p w r d m ∧
                ∀ (b₀ : ℕ) (z q t : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ t →
                  ReturnLevels P a h s δ p w r d b₀ z q t := by
  obtain ⟨L₁,v⟩ := matched_plans
  obtain ⟨L₂,j⟩ := gentle (τ:=1) zero_lt_one
  obtain ⟨L₃,tails⟩ := pair_tails
  refine ⟨max L₁ (max L₂ L₃),?_⟩
  intro l o hl e
  obtain ⟨v₁,v₂⟩ := max_lt_iff.mp e
  obtain ⟨t,t'⟩ := max_lt_iff.mp v₂
  obtain ⟨⟨P⟩,both⟩ := v l o hl v₁
  refine ⟨P,?_⟩
  intro a ha
  have hl' : 2 ≤ l.val := by omega
  obtain ⟨h₀,ph,inside₀⟩ := interiors P hl' zero_lt_one (j l o (by omega) t) ha
  refine ⟨h₀,ph,?_⟩
  intro h z q
  obtain ⟨e,he,f⟩ := Interior.choose hl' zero_lt_one ha (inside₀ h z q)
  refine ⟨e,he,?_⟩
  intro s ps v
  obtain ⟨d,upper,y,u⟩ := f s ps v
  refine ⟨d,upper,y,?_⟩
  intro δ i j
  obtain ⟨p,w,r,m,c⟩ := u δ i j
  exact ⟨p,w,r,m,c,fun b₀ _ _ _ => c.levels hl both (tails l o hl t') b₀⟩

#print axioms returned

end YMCS.Level.PureGuard
