import CloverShellTravel
/-! The Wilson coordinates of clovers are a real positive Gram form on the transported sine matrices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H I J' : Torus.Block}

def dot (A B : Torus.Block) : ℝ := (Aᴴ * B).trace.re / 8

lemma dot_nn (A : Torus.Block) : 0 ≤ dot A A :=
  div_nonneg (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1
    (by norm_num)

lemma dot_swap (A B : Torus.Block) : dot A B = dot B A := by
  have h := congrArg Complex.re (trace_conjTranspose (Bᴴ * A))
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Complex.star_def,Complex.conj_re] at h
  exact congrArg (fun x : ℝ => x/8) h

lemma dot_sub (A B D : Torus.Block) : dot (A-B) D = dot A D - dot B D := by
  simp only [dot,conjTranspose_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,sub_div]

lemma dot_sub_r (A B D : Torus.Block) : dot D (A-B) = dot D A - dot D B := by
  rw [dot_swap,dot_sub,dot_swap A,dot_swap B]

lemma dot_scale (t : ℝ) (A B : Torus.Block) : dot ((t:ℂ) • A) B = t * dot A B := by
  simp only [dot,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_div_assoc]

lemma dot_square (A B : Torus.Block) (t : ℝ) :
    2*t*dot A B ≤ t^2*dot A A + dot B B := by
  have h := dot_nn ((t:ℂ) • A - B)
  rw [dot_sub,dot_sub_r,dot_sub_r,dot_swap B ((t:ℂ) • A),dot_scale,dot_scale,
    dot_swap A ((t:ℂ) • A),dot_scale] at h
  linarith

theorem dot_schwarz (A B : Torus.Block) : |dot A B|^2 ≤ dot A A * dot B B := by
  apply Torus.quadratic (dot_nn A) (abs_nonneg _)
  intro r
  rcases le_total 0 (dot A B) with h|h
  · rw [abs_of_nonneg h]
    exact dot_square _ _ _
  rw [abs_of_nonpos h]
  linarith only [dot_square A B (-r)]

end YMCS.Marked.Shell
end
