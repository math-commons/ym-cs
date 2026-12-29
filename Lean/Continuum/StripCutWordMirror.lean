import StripCutWordProducts
/-! Real-trace Cauchy inequality for a cyclic product cut through an optional central positive factor. Equality at a maximum survives reflection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open YMCS.StripPrice.Cut (Mat)
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B T P Q : Mat I} {S : Finset (Mat I)} {d m l N : ℕ}

omit [DecidableEq I] in
lemma trace_pair (p : P.PosSemidef) (q : Q.PosSemidef) :
    0 ≤ (P*Q).trace.re := by
  let U := CFC.sqrt Q
  have e : Uᴴ * U = Q := by
    rw [(CFC.sqrt_nonneg Q).posSemidef.1.eq,← sq]
    exact CFC.sq_sqrt Q
  have y := (p.mul_mul_conjTranspose_same U).trace_nonneg
  rw [trace_mul_comm,← Matrix.mul_assoc,e,trace_mul_comm] at y
  exact (Complex.nonneg_iff.mp y).1

omit [DecidableEq I] in
lemma mirror_le (A B : Mat I) (p : P.PosSemidef) :
    2*(A*P*B).trace.re ≤ (A*P*Aᴴ).trace.re + (Bᴴ*P*B).trace.re := by
  have c := (Complex.nonneg_iff.mp
    (p.mul_mul_conjTranspose_same (A-Bᴴ)).trace_nonneg).1
  have d : (Bᴴ*P*Aᴴ).trace.re = (A*P*B).trace.re := by
    have h := trace_conjTranspose (A*P*B)
    simpa only [conjTranspose_mul,Matrix.mul_assoc,p.1.eq,Complex.star_def,Complex.conj_re] using congrArg Complex.re h
  simp only [conjTranspose_sub,conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re] at c
  linarith

def Ceiling (S : Finset (Mat I)) (N : ℕ) (C : ℝ) :=
  ∀ X ∈ products S N, X.trace.re ≤ C

lemma mirror_top (p : ∀ X ∈ S, X.PosSemidef) (h : Ceiling S N C)
    (b : d ≤ 1) (u : N = l+d+l) (a : A ∈ products S l) (v : P ∈ products S d)
    (w : B ∈ products S l) (e : (A*P*B).trace.re = C) :
    (A*P*Aᴴ).trace.re = C := by
  subst N
  have r := mirror_le A B (middle_pos p b v)
  have y := h _ (join_product (join_product (adj_product p w) v) w)
  exact le_antisymm (h _ (join_product (join_product a v) (adj_product p a))) (by linarith)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
