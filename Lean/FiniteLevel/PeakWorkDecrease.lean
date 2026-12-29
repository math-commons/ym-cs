import PeakWorkEdit
/-!
# A decrease proportional to the mesh under a local value comparison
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

theorem compact_decrease (ht : 0 < t) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hb : 0 ≤ b) (hk : 0 ≤ K) (J : ℝ) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ (M : Shape) (U : Field M) (o : Site M)
      (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (paths : Axis → List (Tap Axis))
      (V : Axis → Sections M) (A₀ : Field M → ℝ),
      SymmetricForm P h → Matched P paths K → Cap U h → LinkCap U h b →
      LocalProbe V o h R → SmoothProbe U h L V → Negative U h t (curlCost K) V →
      Compares P o h R (b+2) (89+10*L) J U A₀ →
      ∃ W, Edit o h R (b+2) (89+10*L) U W ∧ A₀ W + d*h ≤ A₀ U := by
  obtain ⟨a,h₀,ap,as₀,hp,hs₀,fee⟩ := choose_change ht (fourthCost R K) (meshCost R K L b + 2*J)
  refine ⟨t*a^2/4,h₀,by positivity,hp,hs₀,?_⟩
  intro h hh sm M U o P paths V A₀ f p cap link supp v₀ neg close
  have hs := sm.trans hs₀
  have ha : |a| ≤ 1 := (abs_of_pos ap).le.trans as₀
  have edits (r : ℝ) (h₁ : |r| ≤ 1) := v₀.edit supp cap link hh hs h₁ hl
  have e := f.even_le p supp v₀ cap link hh hs hr hl hb hk neg ha
  have z := mul_le_mul_of_nonneg_left
    (show evenChange P h a U V + 2*J*h ≤ -(t*a^2/2) by linarith only [e,fee h hh sm]) hh.le
  rw [mul_add,← flat_even] at z
  obtain ⟨r,hr₁,drop⟩ := one_sign (t:=t) (h:=h) (a:=a) (B:=A₀) U V (by
    linarith only [z,close _ (edits a ha),close _ (edits (-a) ((abs_neg a).le.trans ha))])
  exact ⟨_,edits _ (hr₁.le.trans ha),drop⟩

#print axioms compact_decrease

end YMCS.Peak.Lattice
