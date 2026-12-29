import FreezeGate

/-!
# Quadratic forms of the same signed two-insertion table
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

def Encoded (V : Cutoff.Panel) (β : ℝ) (l j a b r : ℕ) (L₀ : Fin m → Input → ℂ)
    (W : Fin m → WilsonSlice.Mat V.J) :=
  ∀ n s i k, trace (V.T ^ (n+1+s) * (W k)ᴴ * V.T ^ s * W i) =
    rawAt β l j a b r n L₀ s i k

lemma Encoded.path (h : Encoded V β l j a b r L₀ W) (n s : ℕ) (c₀ : Fin m → ℂ) :
    path V (Padding.combine W c₀) (n+1) s =
      quad (rawAt β l j a b r n L₀ s) c₀ / (Cutoff.raw V 0) ^ (2*s) := by
  unfold Freeze.path Cutoff.reflected quad
  congr 2
  simp only [Padding.combine,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,
    trace_sum,trace_smul,smul_eq_mul,h _ _]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma face_cont (h : Continuous f) (y : Continuous g) (d : Axis) (r s : ℕ) :
    Continuous (face d r s f g) :=
  by
    have u : Continuous (push d (r+s+1) f) :=
      h.comp (f:=fun U : Input => fun z : Chart.Index × Axis => U (row d (r+s+1) z.1,z.2))
        (continuous_pi fun _ => continuous_apply _)
    have v : Continuous (back d r g) :=
      Complex.continuous_conj.comp (y.comp (end_cont r r d))
    exact u.mul v

lemma quad_scale (A : Fin m → Fin m → ℂ) (z : Fin m → ℂ) (x : ℝ) :
    quad (fun i k => (x:ℂ) * A i k) z = x * quad A z := by
  unfold quad
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma marked_eq (p : 0 ≤ β) (N : Shape) (l : ℕ) (f : Input → ℂ) :
    marked β l N f = ((Z N β l).re:ℂ) * signed β l N f := by
  unfold signed expectation
  rw [(strict_trace N p l).1,Complex.ofReal_re,mul_div_cancel₀ _ (by exact_mod_cast (strict_trace N p l).2.ne')]
  rfl

#print axioms Encoded.path
#print axioms face_cont
#print axioms quad_scale
#print axioms marked_eq

end YMCS.Marked.Corner.Freeze
