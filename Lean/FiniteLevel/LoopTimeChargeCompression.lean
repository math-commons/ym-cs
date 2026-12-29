import LoopTimeChargeInfinite
/-!
# The fundamental winding does not preserve multiplication under compression
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open Transfer
lemma polynomial_support {i : ℕ}
    (u : compress A.flow (A.M i ^ 2) = compress A.flow (A.M i) ^ 2)
    (P : Polynomial ℂ) : vector A i P ∈ Transfer.support A.flow := by
  have b := (preserves_square A.flow (A.adjoint i)).mp u
  induction P using Polynomial.induction_on' with
  | add P Q z y => rw [vector_add]; exact Submodule.add_mem _ z y
  | monomial n a =>
    rw [vector_monomial]
    apply Submodule.smul_mem
    induction n with
    | zero => exact invariant_mem A.flow A.fixed
    | succ n ih =>
      rw [pow_succ']
      exact b ⟨_,ih⟩

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable {c : ℝ} (p : 0 < c) (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j)
include p e

theorem compression_fails :
    compress A.flow (A.M i ^ 2) ≠ compress A.flow (A.M i) ^ 2 := by
  intro u
  obtain ⟨m,r⟩ := (lost_half A h a v p e).exists
  have z := (discarded_zero A (modeVector A i m)).mpr
    (polynomial_support A u (Chebyshev.U ℂ m))
  rw [z,norm_zero] at r
  norm_num at r

theorem discontinuous_mode :
    ∀ᶠ m : ℕ in atTop, ¬ ContinuousAt (fun t => A.flow.T t (modeVector A i m)) 0 := by
  filter_upwards [lost_half A h a v p e] with m r q
  have z := (discarded_zero A _).mpr ((at_zero_iff _ _).mp q)
  rw [z,norm_zero] at r
  norm_num at r

end Charge

#print axioms Charge.polynomial_support
#print axioms Charge.compression_fails
#print axioms Charge.discontinuous_mode

end YMCS.Torus.WilsonLoop.Time
