import LevelInnerStep
/-!
# Exclude the bare step and the chart boundary from the remaining descent hypothesis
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

def InnerRemoval (u₀ r : ℝ) (b₀ K₀ : ℕ) (z q v : ℝ) (n : ℕ) (X : ℕ → Record) :=
  ∀ i, 0 < i → i < n → Removal u₀ r b₀ K₀ z q v (X i)

theorem Recorded.interior (c : Buffered P a h s δ p w r u₀ d m)
    (fund : InnerRates g s r σ u₀ d m b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : InnerRemoval u₀ r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X) :
    ActualRoute l s h σ d n X ∧ ∀ i, i < n → Push l K₀ s σ i (X i) (X (i+1)) := by
  have last : AtMesh g.scheme R j (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have time := f.2.2.timing g.dil fund.pos fund.fast last
  have u := (f.support c.choice fund.ready sz).1
  have mesh := fun i (v : i ≤ n) => f.2.2.mesh (S:=g.scheme) rfl last v
  have step (i : ℕ) (hi : i < n) : Push l K₀ s σ i (X i) (X (i+1)) ∧
      Analyzed (account s σ d X) i (clockAt l d σ X (i+1)/2) := by
    have b := mesh (i+1) hi
    have t : Tall m (X (i+1)).shape := by rw [b.1]; exact tall_site fund.height _ _
    have cost := fund.noise R sz _ _ _ ((f.2.2 i hi).previous rfl b) b
    refine (f.2.2 i hi).interior c rfl rfl t ?_ cost (ph i hi)
    by_cases e : i = 0
    · rw [e,f.1]
      exact initial_peak fund c.choice.inner sz j n
    exact fund.inner R sz _ _ (mesh i hi.le) (rep i (Nat.pos_of_ne_zero e) hi)
  refine ⟨⟨c.choice.profile f.2.2 u.1,c.choice.delay,fun _ _ => rfl,
    fun i _ => (profile_one h d i X).symm,fun i _ => integral_nonneg fun _ => norm_nonneg _,
    ?_,fun i hi => (step i hi).2,one_le_pow₀ (by exact_mod_cast l.prop),
    time.large,time.cool,time.back,u.initial d l⟩,fun i hi => (step i hi).1⟩
  intro i _
  refine ⟨(exp_pos _).le,?_⟩
  change exp (-(8*σ*(X i).coupling)) ≤ _
  rw [mul_assoc (-8:ℝ),reset]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem Recorded.inner_checked (c : Buffered P a h s δ p w r u₀ d m)
    (fund : InnerRates g s r σ u₀ d m b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ J X)
    (rep : InnerRemoval u₀ r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X)
    (price : PriceAt s σ (X n)) : Checked g R s h σ d n X := by
  have last : AtMesh g.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  obtain ⟨route,push⟩ := f.interior c fund sz rep ph
  exact ⟨f.1,fun i j => f.2.2.mesh (S:=g.scheme) rfl last j,push,
    (f.support c.choice fund.ready sz).1,f.2.2.timing g.dil fund.pos fund.fast last,
    f.original (S:=g.scheme) rfl σ,route,price⟩

#print axioms Recorded.interior
#print axioms Recorded.inner_checked

end YMCS.Level.PureGuard
