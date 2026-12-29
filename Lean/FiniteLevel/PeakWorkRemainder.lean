import PeakWorkPrice
/-!
# The scaled quadratic variation is accurate up to one power of mesh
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

def errorCost (R K L : ℝ) := 3*(K*(177+20*L)) * (volumeCost R*(88+10*L))

theorem SymmetricForm.error (f : SymmetricForm P h) (c₀ : Coefficients P h K)
    (s₀ : LocalProbe V o h R) (p : SmoothProbe U h L V) (cap : Cap U h)
    (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (ha : |a| ≤ 1) (hl : 0 ≤ L) (hk : 0 ≤ K) :
    |quadratic P h (dual (twist U (a*h) V) h) - quadratic P h (modelField U h a V)|
      ≤ errorCost R K L * h := by
  have e := p.uniform cap hh sm ha hl
  refine (f.compare c₀ hh hk (by positivity : 0 ≤ 177+20*L)
    (fun i => (e i).1) (fun i => (e i).2) (r:=volumeCost R*((88+10*L)*h)) ?_).trans_eq ?_
  · intro i
    rw [remnant_eq]
    exact s₀.price p cap hh sm hr ha hl i
  unfold errorCost
  ring

def evenChange (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h a : ℝ)
    (U : Field M) (V : Axis → Sections M) :=
  quadratic P h (dual (twist U (a*h) V) h) + quadratic P h (dual (twist U (-a*h) V) h) -
    2*quadratic P h (dual U h)

theorem SymmetricForm.even (f : SymmetricForm P h) (c₀ : Coefficients P h K)
    (s₀ : LocalProbe V o h R) (p : SmoothProbe U h L V) (cap : Cap U h)
    (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (ha : |a| ≤ 1) (hl : 0 ≤ L) (hk : 0 ≤ K) :
    let Z := linearFace U h V
    let H := squareFace V
    evenChange P h a U V ≤ a^2 * (form P h Z Z + 2 * form P h (dual U h) H) +
      a^4 * form P h H H + 2*errorCost R K L*h := by
  intro Z H
  have d := (abs_le.mp (f.error c₀ s₀ p cap hh sm hr ha hl hk)).2
  have e := (abs_le.mp (f.error c₀ s₀ p cap hh sm hr (a:=-a)
    (by rwa [abs_neg]) hl hk)).2
  rw [← f.both]
  unfold Z H
  unfold modelField at d e
  unfold evenChange
  linarith only [d,e]

#print axioms SymmetricForm.error
#print axioms SymmetricForm.even

end YMCS.Peak.Lattice
