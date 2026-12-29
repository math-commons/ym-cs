import ProbeAbsorb
/-!
# Product readings on the uncut observation give the cap price on the same history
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

namespace Probe
variable {S K B : ℝ}

def GridReady (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) :=
  Ready (site g.scheme R 0) (betaAt g.scheme 0) (speed g σ)

def Test (l : ℕ+) (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) (n : ℕ) :=
  Reading (betaAt g.scheme 0) (speed g σ) (exactLaw l g.scheme R K₀ 0 n)

lemma trace_nonzero (g : Grid D θ K₀ l.val) (R : Shape3) (n : ℕ) :
    (exactLaw l g.scheme R K₀ 0 n).trace ≠ 0 := by
  rw [exactLaw,Level.shared (B:=g.scheme) rfl, Nat.add_zero]
  exact genuine_ne _ _ _ _

theorem cap_price {J : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ J X)
    (u : Charged s σ (X 0)) (route : ActualRoute l s h σ d n X)
    (push : ∀ i, i < n → Push l K₀ s σ i (X i) (X (i+1)))
    (hn : 0 < n) (t : GridReady g R σ) (e : Test l g R σ n) :
    capMass s (X n) ≤ exp (speed g σ) * ‖capTrace s (X n)‖ ∧ capTrace s (X n) ≠ 0 := by
  cases n with
  | zero => omega
  | succ i =>
    have start : uncut l K₀ 0 (X 0) = (X 0).law := by rw [f.1]; rfl
    have r₁ := receipts (s:=s) (n:=i) (fun j hj => push j (by omega)) start id (fun _ _ => le_rfl)
    have r₂ := receipts (s:=s) push start id (fun _ _ => le_rfl)
    have m₀ := previous route u (Nat.lt_succ_self i) r₁
    have v := route.variation u r₂
    have last : Ready (X (i+1)).shape (X (i+1)).coupling (σ*(X (i+1)).coupling) ∧
        Reading (X (i+1)).coupling (σ*(X (i+1)).coupling) (uncut l K₀ (i+1) (X (i+1))) ∧
        (uncut l K₀ (i+1) (X (i+1))).trace ≠ 0 := by
      rw [f.2.1]
      exact ⟨t,e,trace_nonzero g _ _⟩
    have q₀ := passage (f.2.2 i (Nat.lt_succ_self i)) last.1 last.2.1 last.2.2 m₀ v
    have k₀ : (X (i+1)).coupling = betaAt g.scheme 0 := by rw [f.2.1]
    rw [k₀] at q₀
    exact q₀

theorem direct {J : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ J X)
    (u : Charged s σ (X 0)) (route : ActualRoute l s h σ d n X)
    (push : ∀ i, i < n → Push l K₀ s σ i (X i) (X (i+1)))
    (hn : 0 < n) (t : GridReady g R σ) (e : Test l g R σ n) :
    PriceAt s σ (X n) := by
  have z := cap_price f u route push hn t e
  have h₀ : (X n).coupling = betaAt g.scheme 0 := by rw [f.2.1]
  rw [PriceAt,h₀]
  refine ⟨z.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)),z.2⟩
  change speed g σ ≤ 2 * speed g σ
  have a₀ : 20 ≤ speed g σ := t.large
  linarith only [a₀]

#print axioms cap_price
#print axioms direct

end Probe
end YMCS.Level.PureGuard

