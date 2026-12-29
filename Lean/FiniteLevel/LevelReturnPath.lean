import LevelReturnPush
/-!
# Project every capped intermediate law through the remaining unrestricted channels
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

variable {O : Shape}

def Receipts (s σ : ℝ) (X : ℕ → Record) (n : ℕ) (I J : Laws O) :=
  ∃ H : ℕ → DensitySpace O, H n = asDensity J ∧
    ‖asDensity I - H 0‖ ≤ outside s (X 0).law ∧ ∀ i, i < n →
      ‖H i - H (i+1)‖ ≤ exp (-(8*σ*(X i).coupling)) * fullMass (X i)

lemma receipts (push : ∀ i, i < n → Push l k s σ i (X i) (X (i+1)))
    (start : uncut l k 0 (X 0) = (X 0).law)
    (Q : Laws (X n).shape → Laws O) (q₀ : Shrinking Q) :
    Receipts s σ X n (Q (uncut l k n (X n))) (Q (held s (X n))) := by
  induction n with
  | zero =>
    rw [start]
    refine ⟨fun _ => asDensity (Q (held s (X 0))),rfl,q₀ _ _,?_⟩
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨F,sh,f,fee⟩ := push n (Nat.lt_succ_self n)
    have sh' : Shrinking (Q ∘ F) := fun I J => (q₀ _ _).trans (sh I J)
    obtain ⟨H,last,first,step⟩ := ih (fun i e => push i (by omega)) (Q ∘ F) sh'
    refine ⟨Function.update H (n+1) (asDensity (Q (held s (X (n+1))))),
      Function.update_self _ _ _,?_,?_⟩
    · rw [Function.update_of_ne (by omega : 0 ≠ n+1),← f]
      exact first
    intro i hi
    rw [Function.update_of_ne (by omega : i ≠ n+1)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|j
    · rw [Function.update_self,last]
      exact (q₀ _ _).trans fee
    rw [Function.update_of_ne (by omega : i+1 ≠ n+1)]
    exact step i j

lemma finish_at (u : X n = ⟨M,β,I⟩)
    {f : ∀ (N : Shape), Laws N → Laws N → Prop}
    (r₀ : f (X n).shape (uncut l k n (X n)) (held s (X n))) :
    f M (observed l 1 k n β M) (capLaw s I) := by
  have j : ∀ x : Record, x = ⟨M,β,I⟩ → f x.shape (uncut l k n x) (held s x) →
      f M (observed l 1 k n β M) (capLaw s I) := by
    rintro x rfl
    exact id
  exact j _ u r₀

theorem Recorded.receipts (pay : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r)
    (sz : faces R ≤ 648) {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : Removals a r b₀ K₀ z q v n X) :
    Receipts s σ X n (exactLaw l g.scheme R K₀ j n) (capLaw s J) := by
  have last : AtMesh g.scheme R j (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have ps := f.2.2.pushes pay sz last rep
  have init : uncut l (K₀:ℤ) 0 (X 0) = (X 0).law := by rw [f.1]; rfl
  exact finish_at (s:=s) (k:=K₀) (f:=fun _ => Receipts s σ X n) f.2.1
    (PureGuard.receipts ps init id (fun _ _ => le_rfl))

#print axioms receipts
#print axioms Recorded.receipts

end YMCS.Level.PureGuard
