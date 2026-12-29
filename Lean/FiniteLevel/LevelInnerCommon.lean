import LevelInnerRoute
/-!
# Interior comparison at arbitrarily large common even levels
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
variable {u₀ : ℝ} {b₁ : ℕ}

theorem Recorded.inner_variation (c : Buffered P a h s δ p w r u₀ d m)
    (fund : InnerRates g s r σ u₀ d m b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : InnerRemoval u₀ r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X) :
    ‖asDensity (exactLaw l g.scheme R K₀ j n) - asDensity (capLaw s J)‖ ≤
      (capLaw s J).mass / exp (4*(σ*betaAt g.scheme j)) := by
  obtain ⟨route,push⟩ := f.interior c fund sz rep ph
  have init : uncut l (K₀:ℤ) 0 (X 0) = (X 0).law := by rw [f.1]; rfl
  have rec₀ : Receipts s σ X n (exactLaw l g.scheme R K₀ j n) (capLaw s J) :=
    finish_at (s:=s) (k:=K₀) (f:=fun _ => Receipts s σ X n) f.2.1
      (PureGuard.receipts push init id (fun _ _ => le_rfl))
  have e := route.variation (f.support c.choice fund.ready sz).1 rec₀
  rw [f.2.1] at e
  exact e

theorem interior_tests :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                  ∀ (b₀ : ℕ) (z q t : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ t →
                    InnerLevels P a h s δ p w r u₀ d m b₀ z q t := by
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
  obtain ⟨limit,x,u⟩ := Interior.buffered hl' ha (inside₀ h z q)
  refine ⟨limit,x,?_⟩
  intro u₀ y v₀
  obtain ⟨e,he,f⟩ := u u₀ y v₀
  refine ⟨e,he,?_⟩
  intro s ps v
  obtain ⟨d,upper,y,u⟩ := f s ps v
  refine ⟨d,upper,y,?_⟩
  intro δ i j
  obtain ⟨p,w,r,m,c⟩ := u δ i j
  exact ⟨p,w,r,m,c,fun b₀ _ _ _ => c.levels hl both (tails l o hl t') b₀⟩

#print axioms Recorded.inner_variation
#print axioms interior_tests

end YMCS.Level.PureGuard
