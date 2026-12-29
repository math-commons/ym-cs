import LevelPureRepair
import ResolvedLevel
/-!
# A common even level for all guarded histories and fixed-resolution loop observations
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

open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.InfiniteBox
variable {P : Plan l 1} {d z : ℝ} {H b : ℕ}

def Matched (g : Grid D θ k l.val) :=
  ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
    ∃ t : Trial l k, Shared t V ∧
      (Panels g.scheme k → Constructed k ∧ (t.sees → GapAt k (2*k)))

def Levels (P : Plan l 1) (a δ p w s r : ℝ) (H b : ℕ) (z q d : ℝ) :=
  ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Ready g (s/2) σ ∧ Estimates P a δ p w s r σ g.scheme k H ∧
        Repairs g.scheme l k b z q d (8*σ) a r ∧
        Patch.Pays g.scheme l k b z q d (8*σ) r ∧ Matched g

def Matches (l : ℕ+) :=
  ∀ {D θ : ℝ} {k : ℕ} (g : Grid D θ k l.val), slack k ≤ tolerance (2*k) → Matched g

theorem Band.levels (f : Band P a δ p w m s r) (hl : 32 ≤ l.val) (match₀ : Matches l)
    (H b : ℕ) (hz : 0 < z) (v : z ≤ 1) (hq : 0 < q) (hd : 0 ≤ d) :
    Levels P a δ p w s r H b z q d := by
  obtain ⟨x,hx,xr,work⟩ := prefixes l f.inner H
  have hx' := half_pos hx
  obtain ⟨σ₀,θ₀,i,j,c⟩ := Patch.room l hx' hq hd f.inner
  refine ⟨σ₀,θ₀,i,j,?_⟩
  intro σ hs s₀ θ ht t₀ D hD
  have u := c σ hs s₀ θ ht t₀
  have e : 16*σ ≤ x := by linarith only [u.cap,hx]
  have γ : 0 < 8*σ := by positivity
  have freq := candidates hD ht hl hx' u.ratio u.bare hs u.cap
  have pay := Patch.both (A:=D) (m:=b) hz v γ hd u.ratio u.bare u.descent f.inner u.failure
  have good := repairs (D:=D) b a hz v γ hd u.ratio u.bare u.descent f.inner u.failure
  have calm' := calm (l:=l) (D:=D) hx e u.ratio u.bare
  apply (freq.and_eventually ((high m hD ht).and
    (calm'.and (pay.and (good.and covered))))).mono
  rintro k ⟨⟨g,hg,_⟩,height,noise,paid,gain,room⟩
  exact ⟨g,enlarge hg (xr.trans f.nested.le),f.estimates hg hx xr hs (noise g) height work,
    gain g,paid g,match₀ g room⟩

#print axioms Band.levels

end YMCS.Level.PureGuard
