import LevelReturnPhysical
/-!
# Match the signed transition to the very same guarded push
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

lemma recover_scale {β : ℝ} (u : β/l.val = betaAt g.scheme j) :
    β = betaAt g.scheme (j+1) := by
  rw [← fine_beta (B:=g.scheme) (l:=l) rfl,← u,mul_div_cancel₀ _ (by exact_mod_cast l.ne_zero)]

theorem Passage.analyzed (pay : Patch.Pays g.scheme l K₀ b₀ z q v (8*σ) r)
    (sz : faces R ≤ 648) (f : Passage P a h s δ p w r d i x y)
    (xx : X i = x) (yy : X (i+1) = y)
    (mesh : AtMesh g.scheme R j y)
    (repair : Removal a r b₀ K₀ z q v x)
    (phase : PhaseTest P a h s δ p w r d i x y t) :
    Analyzed (account s σ d X) i t := by
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    obtain ⟨ms,ts⟩ := mesh
    change M = site g.scheme R j at ms
    change β/l.val = betaAt g.scheme j at ts
    subst M
    have ph := phase B (F:=F) core fiber fit guard back pos rfl rfl
    obtain ⟨g₀,k,lo,mid,hi,accept⟩ := guard
    have large : I.mass = (account s σ d X).M i := by
      change _ = fullMass (X i)
      rw [xx]
      rfl
    have e := recover_scale (g:=g) ts
    have gd := pay R sz j i (account s σ d X) g₀ I k large (by
      change _ ≤ exp (-(8*σ*(X i).coupling))
      rw [xx,← e]) (by rw [hi,lo,← e]; exact repair)
    rw [← ts] at gd
    refine phase_step gd accept mid ?_ ?_ ?_ ?_ ph
    · change _ = capTrace s (X i)
      rw [xx]
      rfl
    · change _ = capTrace s (X (i+1))
      rw [yy]
      rfl
    · change _ = capMass s (X i)
      rw [xx]
      rfl
    · change _ = capMass s (X (i+1))
      rw [yy]
      rfl

theorem Passage.error (pay : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r)
    (sz : faces R ≤ 648) (f : Passage P a h s δ p w r d i x y)
    (mesh : AtMesh g.scheme R j y)
    (repair : Removal a r b₀ K₀ z q v x) :
    annulus a r x.law + (Noise.law y.shape y.coupling).real (failure y.shape r) * fullMass x ≤
      exp (-(8*σ*x.coupling)) * fullMass x := by
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    obtain ⟨ms,ts⟩ := mesh
    change M = site g.scheme R j at ms
    change β/l.val = betaAt g.scheme j at ts
    subst M
    have e := recover_scale (g:=g) ts
    have gd := pay R sz j I (by rw [← e]; exact repair)
    rw [← ts,← e] at gd
    exact gd

#print axioms Passage.analyzed
#print axioms Passage.error

end YMCS.Level.PureGuard
