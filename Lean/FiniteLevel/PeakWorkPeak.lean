import PeakWorkDecrease
/-!
# A finite action drop at a peak with small force and quadratic growth
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}

theorem peak_drop (hk : 0 ≤ K) (hb : 0 ≤ b) (hc : 0 < c) (hg : 0 ≤ G) :
    ∃ (R : ℝ) (N : ℕ) (t : ℝ), 0 < R ∧ 0 < N ∧ 0 < t ∧ t ≤ 1 ∧
    ∀ J : ℝ, ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis)
      (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (paths : Axis → List (Tap Axis))
      (A₀ : Field M → ℝ),
      Wide M h (max 1 R) → Cap U h → LinkCap U h b → Attains U h o i →
      SymmetricForm P h → Matched P paths K → PositiveExact P h c →
      Quad (radius h o) h R (4*geo R N) G (dual U h) →
      Force U h (liftKernel paths U (dual U h)) (radius h o) (forceRadius R N) t →
      Compares P o h (2*geo R N) (b+2) (89+10*trialCost R t) J U A₀ →
      ∃ W, Edit o h (2*geo R N) (b+2) (89+10*trialCost R t) U W ∧
        A₀ W + d*h ≤ A₀ U := by
  have m₀ : 0 ≤ curlCost K := by unfold curlCost; positivity
  obtain ⟨R,N,t,h₁,hr,hn,ht,ts,hp,inst⟩ := matched_instability hk hb hc m₀ hg
  refine ⟨R,N,t,hr,hn,ht,ts,?_⟩
  intro J
  have rp := geo_pos hr N
  have lp : 0 ≤ trialCost R t := by unfold trialCost; positivity
  obtain ⟨d,h₂,dp,hq,hs,work⟩ :=
    compact_decrease ht (show 0 ≤ 2*geo R N by positivity) lp hb hk J
  refine ⟨d,min (min (t^3) h₁) h₂,dp,by positivity,(min_le_right _ _).trans hs,?_⟩
  intro h hh sm M U o i P paths A₀ wide cap link att f p pos growth force close
  rw [le_min_iff,le_min_iff] at sm
  obtain ⟨⟨ha,hb₀⟩,hc₀⟩ := sm
  obtain ⟨n,width,neg⟩ := inst t ht le_rfl h hh ha hb₀ M U o i wide cap link att
    P paths p pos growth force
  exact work h hh hc₀ M U o P paths _ A₀ f p cap link (probe_local o h hr N _)
    (width.smooth cap hh ht ts hr hn o) neg close

#print axioms peak_drop

end YMCS.Peak.Lattice
