import LevelPairedUniform
/-!
# The all-depth fixed-stop estimate on the same levels as the loop and clover constructions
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {P : Plan l 1} {z d : ℝ} {H b : ℕ}

def AllDepths (P : Plan l 1) (a δ p w s r : ℝ) (H b : ℕ) (z q d : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Ready g (s/2) σ ∧ Estimates P a δ p w s r σ g.scheme k H ∧
        StopControl l k s r g.scheme ∧ MovingStop P a δ p w s r g.scheme k ∧
        Repairs g.scheme l k b z q d (8*σ) a r ∧
        Patch.Pays g.scheme l k b z q d (8*σ) r ∧ Matched g


theorem Common.upgrade (f : Band P a δ p w m s r) (hl : 2 ≤ l.val) (u : PairTails l)
    (h : Common P a δ p w s r H b z q d) : AllDepths P a δ p w s r H b z q d := by
  obtain ⟨σ₀,θ₀,i,j,c⟩ := h
  refine ⟨σ₀,θ₀,i,j,?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  apply (c σ hs s₀ θ ht t₀ D hD).mono
  rintro k ⟨g,hg,est,rest⟩
  exact ⟨g,hg,est,u.stop hl g hg.1 f.inner f.nested.le,rest⟩

theorem all_depths :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ upper, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
          ∃ p w m e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
            ∃ r, Band P a δ p w m s r ∧
              ∀ (H b : ℕ) (z q d : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ d →
                AllDepths P a δ p w s r H b z q d := by
  obtain ⟨L₁,v⟩ := fixed_level
  obtain ⟨L₂,tails⟩ := pair_tails
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl u
  obtain ⟨t,t'⟩ := max_lt_iff.mp u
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
    Common.upgrade b (by omega) (tails l o hl t') (g H N z q d h₁ h₂ h₃ h₄)⟩

#print axioms Common.upgrade
#print axioms all_depths

end YMCS.Level.PureGuard
