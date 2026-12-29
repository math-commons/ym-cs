import LevelInnerRates
/-!
# Fund both the exact initial step and all subsequent local peak tests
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

def InnerLevels (P : Plan l 1) (a h s δ p w r u₀ : ℝ) (d m b₀ : ℕ) (z q v : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        InnerRates g s r σ u₀ d m b₀ z q v ∧ Delayed P a h s δ p w r σ d g.scheme k ∧
        StopControl l k s r g.scheme ∧ Joined g s h σ d

theorem Buffered.levels (b : Buffered P a h s δ p w r u₀ d m)
    (hl : 32 ≤ l.val) (mat : Matches l) (tail : PairTails l)
    (b₀ : ℕ) (hz : 0 < z) (unit : z ≤ 1) (hq : 0 < q) (hd : 0 ≤ v) :
    InnerLevels P a h s δ p w r u₀ d m b₀ z q v := by
  have f := b.choice
  have i₀ := half_pos f.inner
  obtain ⟨σ₀,θ₀,i,j,c⟩ := Patch.room l i₀ hq hd f.inner
  refine ⟨σ₀/4,θ₀,by positivity,j,?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  have u := c σ hs (by linarith only [s₀,i]) θ ht t₀
  have hf : 0 < 4*σ := by positivity
  have u' := c (4*σ) hf (by linarith only [s₀]) θ ht t₀
  have γ : 0 < 8*σ := by positivity
  have freq := candidates hD ht hl i₀ u.ratio u.bare hs u.cap
  have in₀ := initial_range (A:=D) (m:=l.val) i₀ u.ratio u.bare
  have pay := Patch.all_peaks (A:=D) (m:=b₀) (l:=l) hz unit γ hd u.ratio u.bare u.descent
  have charge := Patch.charge (A:=D) γ f.inner u.failure u.ratio u.bare
  have fast := speed_late (A:=D) (m:=l.val) hs u.ratio u.bare (4*(l.val:ℝ)^d)
  apply (freq.and_eventually ((high (max 4 m) hD ht).and
    (fast.and (in₀.and (pay.and (charge.and (covered.and (eventually_ge_atTop 16)))))))).mono
  rintro k ⟨⟨g,hg,_⟩,height,pace,initial,peak,noise,room,hk⟩
  have k₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have speed₀ := (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_nonneg k₁))).trans
    (pace g)
  have high₀ : max 4 m ≤ g.scheme.H := height
  obtain ⟨high₁,high₂⟩ := max_le_iff.mp high₀
  have base := enlarge hg f.nested.le
  refine ⟨g,⟨base,?_,hs,speed₀,high₂,?_,?_⟩,f.delayed base high₂,
    tail.stop (by omega) g hg.1 f.inner f.nested.le,joined hl hk room base (mat g room)⟩
  · obtain ⟨lo,cost⟩ := speed_price g hf u'.cap
    have t : speed g (4*σ) = 4 * speed g σ := by unfold speed; ring
    refine ⟨hg.1,hg.2.1,by linarith only [t,hg.2.2.1,hg.2.2.2.1],lo,?_⟩
    intro R sz j S e sub
    rw [← speed_initial]
    exact initial hg.1 g high₁ R sz j S e sub _ lo.le cost
  · intro R sz j x y a₀ e
    unfold Surcharge
    rw [a₀.2,e.1,e.2]
    exact noise g R sz j
  rintro R sz j ⟨N,β,I⟩ ⟨rfl,rfl⟩ desc
  exact peak g R sz j I _ ((borel _ _).diff (borel _ _)) desc

#print axioms Buffered.levels

end YMCS.Level.PureGuard
