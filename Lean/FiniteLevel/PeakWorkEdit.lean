import PeakWorkSelect
/-!
# A common action comparison for localized link replacements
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

structure Edit (o : Site M) (h R b c : ℝ) (U W : Field M) : Prop where
  off : ∀ x i, R < radius h o x → W (x,i) = U (x,i)
  links : LinkCap W h b
  faces : ∀ x i j, op.d (Torus.face W x i j) 1 ≤ c*h^2

def Compares (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M))
    (o : Site M) (h R b c J : ℝ) (U : Field M) (A₀ : Field M → ℝ) :=
  ∀ W, Edit o h R b c U W →
    A₀ W - A₀ U ≤ flatAction P h W - flatAction P h U + J*h^2

theorem compares_flat (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (o : Site M)
    (h R b c : ℝ) (U : Field M) : Compares P o h R b c 0 U (flatAction P h) := by
  intro W _
  simp

theorem SmoothProbe.edit (p : SmoothProbe U h L V) (supp : LocalProbe V o h R)
    (cap : Cap U h) (link : LinkCap U h b) (hh : 0 < h) (sm : h ≤ 1)
    (ha : |a| ≤ 1) (hl : 0 ≤ L) :
    Edit o h R (b+2) (89+10*L) U (twist U (a*h) V) := by
  exact ⟨fun x i hx => twist_off U _ V (x,i) (supp i x hx),
    p.new_links link hh sm ha, p.new_cap cap hh sm ha hl⟩

lemma Edit.relax (p : Edit o h R b c U W) (hh : 0 < h)
    (hr : R ≤ s) (hb : b ≤ l) (hc : c ≤ q) : Edit o h s l q U W :=
  ⟨fun x i hx => p.off x i (hr.trans_lt hx),
    fun x i => (p.links x i).trans (mul_le_mul_of_nonneg_right hb hh.le),
    fun x i j => (p.faces x i j).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

#print axioms compares_flat
#print axioms SmoothProbe.edit
#print axioms Edit.relax

end YMCS.Peak.Lattice
