import DoubleTrace
import Mathlib.LinearAlgebra.Trace
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

def flatten (l : ℕ+) (M : Shape) : Space2 l M ≃ₗ[ℝ] (Slot l M → ℝ) where
  toFun x i := x i.1 i.2
  invFun u := WithLp.toLp 2 (wave u)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flatten_basis (i : Slot l M) :
    Module.Basis.ofEquivFun (flatten l M) i = pulse i.1 i.2 := by
  apply (flatten l M).injective
  funext j
  rw [← Module.Basis.ofEquivFun_repr_apply _ _ j,Module.Basis.repr_self]
  rcases i with ⟨x,c⟩
  rcases j with ⟨y,d⟩
  change _ = pulse x c y d
  by_cases h : y = x
  · subst y
    by_cases w : d = c
    · subst d; simp [pulse,unitAxis]
    · simp [pulse,unitAxis,w]
  · simp [pulse,h]

theorem traced (T : Space2 l M →ₗ[ℝ] Space2 l M) :
    axisTrace T = LinearMap.trace ℝ _ T := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.ofEquivFun (flatten l M)),
    Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,flatten_basis,
    Module.Basis.ofEquivFun_repr_apply]
  rw [Fintype.sum_prod_type]
  rfl

theorem log_formula {f : Space2 l M → ℝ} (P : Form f) :
    axisTrace (applyReal P.symm Real.log) = Real.log (LinearMap.det P.op) := by
  let b := P.symm.eigenvectorBasis rfl
  rw [traced,LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace,
    P.symm.det_eq_prod_eigenvalues rfl]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [Real.log_prod (fun i _ => (positive_spectrum P.symm P.positive i).ne')]
  refine sum_congr rfl fun i _ => ?_
  have z : P.op (b i) = P.symm.eigenvalues rfl i • b i := P.symm.apply_eigenvectorBasis _ i
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change b.toBasis.repr (applyReal P.symm Real.log (b i)) i = _
  rw [on_vector _ _ z,map_smul]
  change (Real.log _ • b.toBasis.repr (b.toBasis i)) i = _
  simp

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (inc : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U₀ x.ofLp)) =
        2*A (Slice.displace l M U₀ x.ofLp))
  (deck : ∀ᶠ y in 𝓝 (0 : Space2 l N),
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y)

variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))


include hp inc deck in
/-- Scalar comparison for the normalized Hessian determinants. -/
theorem Double.log_det (h : Tall m M) {b : ℝ} (r : 0 ≤ b)
    (rows : ∀ i j,
      exp (b*dist (anchor l N i) (anchor l N j)) *
        ∑ c : Axis, |applyReal Q.symm Real.log (pulse j c) i c| ≤ C) :
    |log (LinearMap.det P.op) - log (LinearMap.det Q.op)/2| ≤
      Comparison.multiplicity l * Forest.count M * (C*exp (-(b*m))) := by
  rw [← log_formula P,← log_formula Q]
  exact a.image_trace p hp inc deck P Q Real.log h r rows

end Repeated

end
end YMCS.Torus.Vacuum.Forest
