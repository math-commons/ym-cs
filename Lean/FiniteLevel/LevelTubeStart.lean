import LevelTubeDelay
/-!
# The even-level initial charge and the uniform return estimate on the thermal grids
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

def Charged (s σ : ℝ) (x : Record) :=
  fullMass x ≤ 2 * capMass s x ∧
  outside s x.law ≤ exp (-(4*(σ*x.coupling))) * capMass s x

theorem charged (hk : Ready g (s/2) σ) (hs : 0 < s) (b : faces R ≤ 648) (j n : ℕ) :
    Charged s σ (startRecord l n (site g.scheme R j) (betaAt g.scheme j) K₀) := by
  let N := site g.scheme R (n+j)
  let β := betaAt g.scheme (n+j)
  have v : small N (s/2) ⊆ Noise.region N s := by
    intro U h i e f
    exact (marked_defect (half_pos hs).le h i e f).trans (by linarith)
  have z := hk.2.2.2.2 R b (n+j) _ (borel _ s) v
  unfold Charged fullMass capMass startRecord origin
  dsimp only
  rw [site_grid (B:=g.scheme) (l:=l) rfl,beta_grid (B:=g.scheme) (l:=l) rfl]
  have c : (capLaw s (Laws.start N β K₀)).mass = mass β K₀ (Noise.region N s) :=
    clipped_mass K₀ β (borel N s)
  have q : (Laws.start N β K₀).mass = mass β K₀ (Set.univ : Set (Field N)) := by
    rw [SiteCut.Positive.mass,Measure.restrict_univ]
    rfl
  exact ⟨q.trans_le (z.1.trans_eq (congrArg (2 * ·) c.symm)),
    (clipped_loss K₀ β (borel N s)).trans_le
      (z.2.1.trans_eq (congrArg (exp (-(4*(σ*β))) * ·) c.symm))⟩

def Supported (s : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  fullMass (X 0) ≤ 2*capMass s (X 0) ∧ ∀ i, i < n →
    fullMass (X (i+1)) ≤ fullMass (X i) ∧
    fullMass (X (i+1)) ≤ 2*capMass s (X (i+1-d)) ∧
    (d ≤ i+1 → fullMass (X (i+1)) ≤ capMass s (X (i+1-d)))

theorem Recorded.support (c : Choice P a h s δ p w r d m)
    (hk : Ready g (s/2) σ) (b : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X) :
    Charged s σ (X 0) ∧ Supported s d n X := by
  have u := f.1.symm ▸ charged hk (c.inner.trans c.nested) b j n
  exact ⟨u,u.1,fun i e => ⟨(f.2.2 i e).drop.1,f.2.2.delay c.arrive u.1 e,
    f.2.2.late c.arrive e⟩⟩

#print axioms charged
#print axioms Recorded.support

end YMCS.Level.PureGuard
