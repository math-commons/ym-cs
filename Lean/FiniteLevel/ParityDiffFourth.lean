import ParityDiffScalar
/-!
# A summable fourth-difference bound on the full weighted line

The diagonal subtraction gives four powers of the inverse folded
radius with constants independent of both frequencies and the mesh.
The centered model alone has the same estimate after division by N.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

def fourth (a : ℕ → ℝ) := a 4 - 4*a 3 + 6*a 2 - 4*a 1 + a 0

lemma Control.fourth_bound {ι : Type} {T : ι → ℝ} {f : ι → ℕ → ℝ} (a : Control T 4 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |T i ^ 4 * fourth (f i)| ≤ C := by
  obtain ⟨C,h,k⟩ := a.2.2.2.2 0
  refine ⟨C,h,fun i => ?_⟩
  have e : T i ^ 4 * fourth (f i) = step T (step T (step T (step T f))) i 0 := by
    simp [step,fourth]
    ring
  rw [e]
  exact k i

def derivative (k : Grid L) := -(Fourier.phase L k.2.2).im / stiffness k

def residual (p k : Grid L) :=
  derivative k * (Bloch.scalar (q p) (q (moveBy p k)) -
    Bloch.scalar (q p) (q p) * filters k)

def reference (k : Grid L) := derivative k * filters k / (L:ℝ)

def decay (k : Grid L) := (((extent k:ℝ)+1)^4)⁻¹

lemma derivative_kernel (k : Grid L) : lineKernel k = Complex.I * (derivative k:ℂ) := by
  have h := Sample.kernel_real ⟨L,k,k⟩ 0
  simpa only [Sample.gradient,Sample.freq,Sample.atZ,translate_zero] using! h

lemma reference_control (d : ℕ) :
    Control Sample.span d (fun i n => reference (i.atZ n)) := by
  have b : Bounded (fun i _ => (Sample.span i)⁻¹) := by
    intro n
    refine ⟨1,zero_le_one,fun i => ?_⟩
    dsimp only
    rw [abs_of_pos (inv_pos.mpr i.span_pos)]
    exact inv_le_one_of_one_le₀ i.span_one
  have e : (fun (i : Sample) n => reference (i.atZ n)) =
      (fun i n => i.scale * Sample.gradient i n * filters (i.atZ n) * (i.span)⁻¹) := by
    funext i n
    change Sample.gradient i n * filters (i.atZ n) / i.size = _
    rw [Sample.scale]
    field_simp [i.size_pos.ne',i.span_pos.ne']
  rw [e]
  exact ((Sample.kernel_control d).mul (Sample.filter_match d).value).mul (.fixed b)

theorem residual_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (p k : Grid L),
      |fourth (fun n => residual p (translate n k))| ≤ C * decay k := by
  obtain ⟨C,h,e⟩ := (Sample.kernel_defect 4).fourth_bound
  refine ⟨C,h,fun L p k => ?_⟩
  have a := e ⟨L,p,k⟩
  rw [abs_mul,abs_of_pos (pow_pos (Sample.span_pos _) 4),mul_comm] at a
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

theorem reference_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (k : Grid L),
      |fourth (fun n => reference (translate n k))| ≤ C * decay k := by
  obtain ⟨C,h,e⟩ := (reference_control 4).fourth_bound
  refine ⟨C,h,fun L k => ?_⟩
  have a := e ⟨L,k,k⟩
  rw [abs_mul,abs_of_pos (pow_pos (Sample.span_pos _) 4),mul_comm] at a
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

#print axioms derivative_kernel
#print axioms residual_fourth
#print axioms reference_fourth
end YMCS.Curvature.Block.Wilson.Differences
end
