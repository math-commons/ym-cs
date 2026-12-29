import PeakClearModel
/-!
# Ordering the mesh choice after the geometry and local comparison price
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

structure Fine (h R r J d b : ℝ) : Prop where
  link : b*h ≤ 1
  fee : 2*J*h ≤ 1
  start : h ≤ R
  last : h*r ≤ 1
  low : h < d

theorem fine_exists (hr : 0 < R) (hd : 0 < d) (hp : 0 < t) (r J b : ℝ) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ t ∧ ∀ h, 0 < h → h ≤ h₀ → Fine h R r J d b := by
  refine ⟨min t (min R (min (d/2) (min (smallRatio 4 b) (min (smallRatio 4 (2*J))
    (smallRatio 4 r))))),?_,min_le_left _ _,?_⟩
  · exact lt_min hp (lt_min hr (lt_min (by positivity)
      (lt_min (smallRatio_pos (by norm_num) _) (lt_min
        (smallRatio_pos (by norm_num) _) (smallRatio_pos (by norm_num) _)))))
  intro h hh z
  simp only [le_min_iff] at z
  obtain ⟨_,hs,low,a₀,b₀,c₀⟩ := z
  have pay {a : ℝ} (e : h ≤ smallRatio 4 a) : a*h ≤ 1 :=
    (smallRatio_pay hh e).trans_eq (by norm_num)
  exact ⟨pay a₀,pay b₀,hs,(mul_comm _ _).le.trans (pay c₀),by linarith⟩

def rangeCost (R : ℝ) (N : ℕ) :=
  max (max (max 1 R) (forceRadius R N)) (17*(4*geo R N))

def edgeCost (b : ℝ) := max (4*b) (b+2)
def faceCost (b R t : ℝ) := max (fadeCost b) (89+10*trialCost R t)

#print axioms fine_exists

end YMCS.Peak.Lattice
