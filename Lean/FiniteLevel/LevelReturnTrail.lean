import LevelReturnNorm
/-!
# Observed variation estimates and the thermal trail at every intermediate stop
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

variable {O : Shape} {J : Laws O} {t₀ : ℕ}

theorem Receipts.trail {I : Laws O} (e : Receipts s σ X i I J) (u : Charged s σ (X 0))
    (time : Timing l d n σ X) (p₀ : i ≤ n) (end₀ : J.mass = capMass s (X i)) :
    Trail (account s σ d X) I J (clockAt l d σ X) ((l.val:ℝ)^d) i := by
  have step (j : ℕ) (b : j ≤ i) : 1 ≤ exp ((l.val:ℝ)^d * clockAt l d σ X j) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity)
      ((show (0:ℝ) ≤ 4 by norm_num).trans (time.large j (b.trans p₀))))
  obtain ⟨H,last,k,r₀⟩ := e
  refine ⟨end₀,H,last,?_,?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_left ?_ (step 0 (Nat.zero_le _)))
    · rw [mul_assoc,reset,neg_mul]
      exact k.trans u.2
    · rw [mul_assoc,reset,neg_mul]
      exact (norm_nonneg _).trans (k.trans u.2)
  intro j hj
  have a := r₀ j hj
  exact a.trans (le_mul_of_one_le_left ((norm_nonneg _).trans a) (step j hj.le))

theorem Recorded.prefix (pay : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r)
    (sz : faces R ≤ 648) {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : Removals a r b₀ K₀ z q v n X)
    (hi : i ≤ n)
    {L : Laws (site g.scheme R (t₀+j))}
    (end₀ : X i = ⟨_,betaAt g.scheme (t₀+j),L⟩) :
    Receipts s σ X i (exactLaw l g.scheme R K₀ (t₀+j) i) (capLaw s L) := by
  have last : AtMesh g.scheme R j (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have ps := f.2.2.pushes pay sz last rep
  have init : uncut l (K₀:ℤ) 0 (X 0) = (X 0).law := by rw [f.1]; rfl
  exact finish_at (s:=s) (k:=K₀) (f:=fun _ => Receipts s σ X i) end₀
    (PureGuard.receipts (fun b e => ps b (e.trans_le hi)) init id (fun _ _ => le_rfl))

theorem Recorded.variation (c : Choice P a h s δ p w r d m)
    (fund : Funding g a s r σ d b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : Removals a r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X) :
    ‖asDensity (exactLaw l g.scheme R K₀ j n) - asDensity (capLaw s J)‖ ≤
      (capLaw s J).mass / exp (4*(σ*betaAt g.scheme j)) := by
  have e := (f.route c fund sz rep ph).variation (f.support c fund.ready sz).1
    (f.receipts fund.repair sz rep)
  rw [f.2.1] at e
  exact e

#print axioms Receipts.trail
#print axioms Recorded.prefix
#print axioms Recorded.variation

end YMCS.Level.PureGuard
