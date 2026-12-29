import LevelInnerGuard
/-!
# Choose the repair region strictly inside a preassigned angular chart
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

theorem Interior.buffered (hl : 2 ≤ l.val) (ha : 0 < a) (f : Interior P a h) :
    ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
      ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
        ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
          ∃ p w r m, Buffered P a h s δ p w r u₀ d m := by
  obtain ⟨m₀,v,y,c⟩ := covers f.pos ha
  refine ⟨min a (Real.sqrt (2*v)/8),by positivity,?_⟩
  intro u₀ hu top
  obtain ⟨ua,price⟩ := le_min_iff.mp top
  have vv : (4*(2*u₀))^2/2 ≤ v := by
    have e : 4*(2*u₀) ≤ Real.sqrt (2*v) := by linarith only [price]
    have k := pow_le_pow_left₀ (by positivity) e 2
    rw [Real.sq_sqrt (by positivity)] at k
    linarith only [k]
  have cov := (c _ (by positivity) vv).2.1
  obtain ⟨b₁,_,hit⟩ := travel h (by positivity : 0 < (4*u₀)^2/2)
  obtain ⟨m₂,e,o,t⟩ := covers (rad_pos f.pos b₁) hu
  refine ⟨e,o,?_⟩
  intro s hs le
  obtain ⟨nest,enter,_⟩ := t s hs le
  have bnd : s ≤ (4*(2*u₀))^2/2 := nest.trans (by nlinarith)
  obtain ⟨outer,_,d₀,_,arr⟩ := c s hs (bnd.trans vv)
  let d := max d₀ (b₁+1)
  have db : b₁ < d := (Nat.lt_succ_self b₁).trans_le (le_max_right _ _)
  have y₀ : 0 < d := Nat.zero_le _ |>.trans_lt db
  obtain ⟨upper,x,j⟩ := narrow hl zero_lt_one ha f d
  refine ⟨d,upper,x,?_⟩
  intro δ low high
  obtain ⟨p,w,N⟩ := j δ low high
  obtain ⟨m₁,c,z,k⟩ := capture_threshold l N.pos N.width
  obtain ⟨r,u,v,t,j⟩ := Noise.lower l hs z
  let m := max m₀ (max m₁ m₂)
  have a₀ : m₀ ≤ m := le_max_left _ _
  have a₁ : m₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have a₂ : m₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨p,w,r,m,⟨f,u,v,outer,y₀,covered_smaller cov a₀ bnd,
    reaches_later f.pos arr (le_max_left _ _),N,?_⟩,hu,ua,covered_smaller cov a₀ le_rfl,?_⟩
  · intro M W tall ft back
    have g := k (fun i => a₁.trans (tall i)) ft.1
    exact screen (shrink g t.le) v.le j.le outer (back.returns y₀ f.pos f.links)
  intro M W tall bk guard
  have incl := enter M (fun i => a₂.trans (tall i))
  exact bk.reframe db (incl.trans (tube_mono (half_le_self (rad_pos f.pos _).le)))
    (reaches_later f.pos hit (Nat.le_succ _)) nest guard

#print axioms Interior.buffered

end YMCS.Level.PureGuard
