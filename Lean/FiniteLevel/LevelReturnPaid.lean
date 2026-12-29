import LevelReturnSigned
/-!
# A single terminal phase bound prices every earlier observation grid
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

theorem Checked.speed_at (f : Checked g R s h σ d n X) (hi : i ≤ n) :
    (l.val:ℝ)^d * clockAt l d σ X i = (l.val:ℝ)^(n-i) * speed g σ := by
  rw [reset,(f.grid i hi).2,speed_initial]

theorem Checked.fast (hl : 32 ≤ l.val) (f : Checked g R s h σ d n X) (hi : i < n) :
    32 * clockAt l d σ X (i+1) ≤ clockAt l d σ X i := by
  have v : 0 < (l.val:ℝ)^d := by positivity
  have nn := (show (0:ℝ) ≤ 4 by norm_num).trans (f.time.large _ hi)
  apply le_of_mul_le_mul_left _ v
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (32:ℝ) ≤ l.val)
    (mul_nonneg v.le nn)).trans_eq ?_
  rw [f.speed_at hi,f.speed_at hi.le,show n-i=n-(i+1)+1 by omega,pow_succ',mul_assoc]

theorem Checked.paid (hl : 32 ≤ l.val) (f : Checked g R s h σ d (n+j) X)
    (hn : 0 < n) {J : Laws (site g.scheme R j)}
    (end₀ : X n = ⟨_,betaAt g.scheme j,J⟩) :
    Thermal.Paid (exactLaw l g.scheme R K₀ j n) (capLaw s J)
      ((l.val:ℝ)^j*(3*speed g σ)) := by
  have y : n ≤ n+j := Nat.le_add_right _ _
  have init : uncut l (K₀:ℤ) 0 (X 0) = (X 0).law := by rw [f.start]; rfl
  have rec₀ : Receipts s σ X n (exactLaw l g.scheme R K₀ j n) (capLaw s J) :=
    finish_at (s:=s) (k:=K₀) (f:=fun _ => Receipts s σ X n) end₀
      (receipts (fun b e => f.steps b (e.trans_le y)) init id (fun _ _ => le_rfl))
  have t₀ : (capLaw s J).mass = capMass s (X n) := by rw [end₀]; rfl
  obtain ⟨mass₀,H,last,first,step⟩ := rec₀.trail f.first f.time y t₀
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨_,_,i,_,_,f.witness,y,f.fast hl y,?_,?_,mass₀,H,last,first,step⟩
  · rw [mul_assoc,f.speed_at y,show i.succ+j-(i+1)=j by omega]
    ring
  exact (Level.shared (B:=g.scheme) (l:=l) rfl R j i.succ K₀).trans f.source

#print axioms Checked.fast
#print axioms Checked.paid

end YMCS.Level.PureGuard
