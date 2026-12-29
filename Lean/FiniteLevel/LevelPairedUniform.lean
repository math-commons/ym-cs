import LevelPairedStop
/-!
# A fixed observation grid for all refinements and all five thermal boxes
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

def PairTails (l : ℕ+) :=
  ∀ k : ℕ, ∀ r, 0 < r → ∃ m α, 0 < α ∧ FixedFaces l k m α r

theorem pair_tails :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → PairTails l := by
  obtain ⟨L,f⟩ := YMCS.Descent.uniform_plaquettes (τ:=1) zero_lt_one
  refine ⟨L,?_⟩
  intro l o h t k r hr
  obtain ⟨m,α,_,_,ha,_,_,u⟩ := f l o h t k
  exact ⟨m,α,ha,u r hr⟩

theorem PairTails.stop (h : PairTails l) (hl : 2 ≤ l.val)
    (g : Grid D θ k l.val) (e : Even k) (hr : 0 < r) (rs : r ≤ s) :
    StopControl l k s r g.scheme := by
  obtain ⟨q,e⟩ := e
  rw [← two_mul] at e
  subst k
  obtain ⟨m,α,ha,v⟩ := h q r hr
  have u := g.small
  obtain ⟨B,c,f⟩ := rates v ha hr (show 0 < 648*(π*θ)^3 by positivity)
  refine ⟨c,f.pos,?_,?_⟩
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((growing g).const_mul_atTop f.pos))
  filter_upwards [late_mesh g m B] with j z
  intro R b n
  dsimp only
  intro P a δ p w C A G I fee d history
  obtain ⟨i,_,t,y,q⟩ := history.absolute hl f rs (z R b)
  exact ⟨i,t,y,q⟩

#print axioms pair_tails
#print axioms PairTails.stop

end YMCS.Level.PureGuard
