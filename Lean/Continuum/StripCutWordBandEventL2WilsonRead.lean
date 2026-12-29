import StripCutWordBandEventL2WilsonTransfer
/-! Every entry in the finite quadratic form can be read directly from the signed slope and the original one-slice marked integrals. No density evaluation is needed. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def first (β : ℝ) (k : ℤ) (u : Word A B 0) (m s r : ℕ) (f : C(SliceSpace A B,ℝ)) :=
  2 * radius f * slopeAt β k u (m+2*r*s) s r (single A B (readMask f))

def second (β : ℝ) (k : ℤ) (m s r : ℕ) (f : C(SliceSpace A B,ℝ)) :=
  2 * radius f * marked β k (readMask f) m (2*(2*r)*s+(4*s-1)) - radius f

lemma first_eq (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ)
    (z : 0 < s) (f : C(SliceSpace A B,ℝ)) :
    first β k u m s r f =
      score (baseLaw β k A B m s r) (SignedMeasure.rnDeriv (change β k u m s r) (baseLaw β k A B m s r)) f := by
  rw [first,reads p k _ _ m r z,score_mask (finite p k u m r z).1 f]
  rfl

lemma second_eq (p : 0 ≤ β) (k : ℤ) (m s r : ℕ) (f : C(SliceSpace A B,ℝ)) :
    second β k m s r f = ∫ x, f x ∂baseLaw β k A B m s r := by
  let ρ := baseLaw β k A B m s r
  letI : IsProbabilityMeasure ρ := law_probability p k _ _ _ _
  rw [second,on_slice p]
  have y := integral_sub ((mask_int ρ (readMask f)).const_mul (2*radius f))
    (integrable_const (μ:=ρ) (radius f))
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at y
  refine y.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  exact restore f x

def readTable {ι : Type} (β : ℝ) (k : ℤ) (u : Word A B 0) (m s r : ℕ)
    (b : ι → C(SliceSpace A B,ℝ)) (F : Finset ι) (d : ι → ℝ) :=
  quadraticForm F d (fun i => first β k u m s r (b i))
    (fun i j => second β k m s r (b i * b j))

theorem read_table {ι : Type} (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ)
    (z : 0 < s) (b : ι → C(SliceSpace A B,ℝ)) (F : Finset ι) (d : ι → ℝ) :
    readTable β k u m s r b F d = table b (baseLaw β k A B m s r) (change β k u m s r) F d := by
  simp only [readTable,first_eq p k u m r z,second_eq p,ContinuousMap.mul_apply,table]
  rfl

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
