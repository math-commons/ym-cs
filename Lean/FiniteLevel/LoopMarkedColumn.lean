import LoopMarkedPaths
import LoopMarkedRayTrace

/-!
# Extract the real response rows of a linear color displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction


abbrev Map (ι : Type) := (ι → T) →ₗ[ℝ] T

def rows (P : Map ι) : Rows ι := fun a i => P (pulse i.1 i.2) a

def natural (P : Map ι) : Prop := ∀ g X, P (act g X) = Colour.adjoint g (P X)

lemma split (X : ι → T) :
    X = ∑ i : ι × Axis, X i.1 i.2 • pulse i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [sum_eq_single j]
  · simpa [pulse] using decompose (X j)
  · intro i _ h
    simp [pulse,h]
  · simp

lemma row_value (P : Map ι) (X : ι → T) : angle (rows P) X = P X := by
  conv_rhs => rw [split X,map_sum]
  ext b
  simp [angle,form,rows,mul_comm]

lemma natural.equivariant {P : Map ι} (h : natural P) :
    Equivariant (rows P) := by
  intro g _ i a
  rw [row_value,row_value,h]

def pairing (P Q : Map ι) := ∑ i, scalar (rows P) i * scalar (rows Q) i

lemma determinant (P : Map ι) (h : natural P) (hr : 0 < r) :
    (∫ X, (Colour.lie (ε • P X)).det ∂product ι r) =
      (((ε^2) * factor r * (3*pairing P P) : ℝ) : ℂ) := by
  have e (X : ι → T) : (Colour.lie (ε • P X)).det =
      ((ε:ℂ)^2) * (field (rows P) X).det := by
    rw [field,row_value,Colour.measure,Colour.measure,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,Complex.ofReal_mul,Complex.ofReal_pow]
  simp_rw [e]
  rw [integral_const_mul,isotropic_det hr (equivariant_gram h.equivariant h.equivariant)]
  simp [pairing,mul_assoc]

lemma tensor (P Q : Map ι) (h : natural P) (k : natural Q) (hr : 0 < r)
    (i j u v : Color) :
    (∫ X, Colour.lie (ε • P X) i j * Colour.lie (ε • Q X) u v ∂product ι r) =
      (((ε^2) * factor r * pairing P Q : ℝ) : ℂ) * casimir i j u v := by
  have e (X : ι → T) : Colour.lie (ε • P X) i j * Colour.lie (ε • Q X) u v =
      ((ε:ℂ)^2) * (field (rows P) X i j * field (rows Q) X u v) := by
    simp only [field,row_value,Colour.times,Matrix.smul_apply,Complex.real_smul]
    ring
  simp_rw [e]
  rw [integral_const_mul,isotropic_pair hr (equivariant_gram h.equivariant k.equivariant)]
  simp [pairing,mul_assoc]

#print axioms split
#print axioms row_value
#print axioms natural.equivariant
#print axioms determinant
#print axioms tensor
end YMCS.Torus.WilsonLoop.Marked.Ball

