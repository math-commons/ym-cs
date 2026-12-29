import LevelTubeStart
/-!
# Uniform delayed histories for all observation levels and all depths on the common grids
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

open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.InfiniteBox

def Delayed (P : Plan l 1) (a h s δ p w r σ : ℝ) (d : ℕ) (S : Schedule) (k : ℕ) :=
  ∀ R, faces R ≤ 648 → ∀ j n,
    let M := site S R j
    let β := betaAt S j
    let J := exactLaw l S R k j n
    ∃ C A G I b y X, History P a δ p w s r k n M β C A G I b y ∧
      Recorded P a h s δ p w r d n M β k I X ∧ Charged s σ (X 0) ∧ Supported s d n X ∧
      J.trace = genuine S k (n+j) R ∧ ‖asDensity J - asDensity (capLaw s I)‖ ≤ b + y

theorem Choice.delayed (f : Choice P a h s δ p w r d m)
    (hk : Ready g (s/2) σ) (e : m ≤ g.scheme.H) :
    Delayed P a h s δ p w r σ d g.scheme K₀ := by
  intro R z j n
  obtain ⟨C,A,G,I,b,y,X,hist,rec₀⟩ := f.run K₀ n (positive g.scheme j) (tall_site e R j)
  obtain ⟨u,v⟩ := rec₀.support f hk z
  exact ⟨C,A,G,I,b,y,X,hist,rec₀,u,v,Level.shared (l:=l) (B:=g.scheme) rfl R j n K₀,
    hist.compare⟩

def ReturnLevels (P : Plan l 1) (a h s δ p w r : ℝ) (d b₀ : ℕ) (z q t : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Ready g (s/2) σ ∧ 4*(l.val:ℝ)^d ≤ speed g σ ∧
        Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
        Repairs g.scheme l k b₀ z q t (8*σ) a r ∧
        Patch.Pays g.scheme l k b₀ z q t (8*σ) r ∧ Matched g

theorem Choice.levels (f : Choice P a h s δ p w r d m) (hl : 32 ≤ l.val)
    (mat : Matches l) (tail : PairTails l)
    (b₀ : ℕ) {z : ℝ} (hz : 0 < z) (v : z ≤ 1) (hq : 0 < q) (hd : 0 ≤ t) :
    ReturnLevels P a h s δ p w r d b₀ z q t := by
  have i₀ := half_pos (f.inner.trans f.nested)
  obtain ⟨σ₀,θ₀,i,j,c⟩ := Patch.room l i₀ hq hd f.inner
  refine ⟨σ₀,θ₀,i,j,?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  have u := c σ hs s₀ θ ht t₀
  have γ : 0 < 8*σ := by positivity
  have freq := candidates hD ht hl i₀ u.ratio u.bare hs u.cap
  have pay := Patch.both (A:=D) (m:=b₀) hz v γ hd u.ratio u.bare u.descent f.inner u.failure
  have good := repairs (D:=D) b₀ a hz v γ hd u.ratio u.bare u.descent f.inner u.failure
  have fast := speed_late (A:=D) (m:=l.val) hs u.ratio u.bare (4*(l.val:ℝ)^d)
  apply (freq.and_eventually ((high m hD ht).and
    (fast.and (pay.and (good.and covered))))).mono
  rintro k ⟨⟨g,hg,_⟩,height,pace,paid,gain,room⟩
  have k₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := g.level; omega)
  have speed₀ := (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_nonneg k₁))).trans
    (pace g)
  exact ⟨g,hg,speed₀,f.delayed hg height,tail.stop (by omega) g hg.1 f.inner f.nested.le,
    gain g,paid g,mat g room⟩

#print axioms Choice.delayed
#print axioms Choice.levels

end YMCS.Level.PureGuard
