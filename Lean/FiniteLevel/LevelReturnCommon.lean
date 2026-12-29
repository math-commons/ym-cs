import LevelReturnGap
/-!
# Matched levels with proved real returns and conditional thermal observables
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
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

def CommonLevels (P : Plan l 1) (a h s δ p w r : ℝ) (d b₀ : ℕ) (z q t : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Funding g a s r σ d b₀ z q t ∧
        Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
        Joined g s h σ d

theorem finite_tests :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
            ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
              ∃ p w r m, Choice P a h s δ p w r d m ∧
                ∀ (b₀ : ℕ) (z q t : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ t →
                  CommonLevels P a h s δ p w r d b₀ z q t := by
  obtain ⟨L,u⟩ := returned
  refine ⟨L,?_⟩
  intro l odd hl hi
  obtain ⟨P,b⟩ := u l odd hl hi
  refine ⟨P,?_⟩
  intro a ha
  obtain ⟨h₀,y,v⟩ := b a ha
  refine ⟨h₀,y,?_⟩
  intro h pos hh
  obtain ⟨e,o,z⟩ := v h pos hh
  refine ⟨e,o,?_⟩
  intro s ps le
  obtain ⟨d,j,f,r⟩ := z s ps le
  refine ⟨d,j,f,?_⟩
  intro δ i t
  obtain ⟨p,w,r,m,c,b⟩ := r δ i t
  refine ⟨p,w,r,m,c,?_⟩
  intro b₀ z q v pos₀ unit pq vv
  obtain ⟨σ₀,θ₀,lo,hi,choose⟩ := b b₀ z q v pos₀ unit pq vv
  refine ⟨σ₀,θ₀,lo,hi,?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  apply ((choose σ hs s₀ θ ht t₀ D hD).and_eventually
    ((eventually_ge_atTop 16).and covered)).mono
  rintro k ⟨⟨g,u,v,all,stop,repair,pay,both⟩,hk,w₀⟩
  exact ⟨g,⟨u,hs,v,repair,pay⟩,all,stop,joined hl hk w₀ u both⟩

#print axioms finite_tests

end YMCS.Level.PureGuard
