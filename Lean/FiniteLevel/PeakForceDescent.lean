import PeakForceCyclic
/-!
# Finite local improvement from two value comparisons and one-link response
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
variable {χ : Site M → ℝ} {Y₀ : Field M}

theorem local_improvement (hk : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) (hq : 0 < q) :
    ∃ L B C : ℝ, 1 ≤ L ∧ b+2 ≤ B ∧ 5 ≤ C ∧
    ∀ J m : ℝ, ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1/2 ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis)
      (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (paths : Axis → List (Tap Axis))
      (A₀ : Field M → ℝ),
      Wide M h L → Cap U h → LinkCap U h b → Attains U h o i →
      SymmetricForm P h → Matched P paths K → PositiveExact P h c →
      Model P o h L B C J q U A₀ →
      Response o h L m U (liftKernel paths U (dual U h)) A₀ →
      ∃ W, Edit o h L B C U W ∧ A₀ W + h^8 < A₀ U := by
  obtain ⟨L,B,C,t,hw,b₀,c₀,ht,_,main⟩ := descent_or_force hk hb hc hq
  refine ⟨L,B,C,hw,b₀,c₀,?_⟩
  intro J m
  obtain ⟨h₁,hp,_,work⟩ := main J
  have p := smallRatio_pos ht (1+m)
  refine ⟨min (min h₁ (1/2)) (smallRatio t (1+m)),by positivity,
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro h hh sm M U o i P paths A₀ wide cap link peak sy match₀ pos law resp
  rw [le_min_iff,le_min_iff] at sm
  by_contra! no
  have stable : Holds o h L B C U A₀ := fun W e => by linarith only [no W e]
  have force := resp.force cap link hh sm.1.2 (stable.restrict hh le_rfl b₀ c₀)
    ht.le ((smallRatio_pay hh sm.2).trans (by linarith))
  exact work h hh sm.1.1 M U o i P paths A₀ wide cap link peak sy match₀ pos law stable force

#print axioms local_improvement

end YMCS.Peak.Lattice
