import StripCutMixSew
/-! A word uses one bounded mask per slice. Empty masks allow arbitrary gaps. Reverse the order for its reflected copy. -/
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
open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical MatrixOrder
open Bridge YMCS.Torus.Bridge.Strip
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable {I J : Type} [Fintype I] [Fintype J] {A B : Type}
  [TopologicalSpace A] [TopologicalSpace B] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B] {ν : Measure B} {ξ : Measure A}
  [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]
  [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
  {O : Bridge.Open A B J ν} (T : Gate O I)
variable {d : ℕ}

abbrev Tape (A : Type) [MeasurableSpace A] (d : ℕ) := Fin (d+1) → Mask A

def chain {X : Type} (P : X → Matrix I I ℂ) : (d : ℕ) → (Fin (d+1) → X) → Matrix I I ℂ
  | 0, u => P (u 0)
  | n+1, u => chain P n (fun i => u i.succ) * P (u 0)

def forward (B : Type) [MeasurableSpace B] :
    (d : ℕ) → Tape A d → Mask (Patch A B d)
  | 0, u => slice B (u 0)
  | n+1, u => YMCS.Torus.Bridge.Strip.concat (m := 0) (n := n) (by omega)
      (slice B (u 0)) (forward B n (fun i => u i.succ))

def backward (B : Type) [MeasurableSpace B] :
    (d : ℕ) → Tape A d → Mask (Patch A B d)
  | 0, u => slice B (u 0)
  | n+1, u => YMCS.Torus.Bridge.Strip.concat (m := n) (n := 0) rfl
      (backward B n (fun i => u i.succ)) (slice B (u 0))

variable [IsTopologicalGroup A] [IsTopologicalGroup B]
    [ξ.IsHaarMeasure] [ν.IsHaarMeasure]

lemma forward_value (u : Tape A d) :
    T.value ξ (forward B d u) = chain (fun f => T.value ξ (slice B f)) d u := by
  induction d with
  | zero => rfl
  | succ n ih => rw [forward,T.join,ih,chain]

lemma backward_value (u : Tape A d) :
    T.value ξ (backward B d u) = (chain (fun f => T.value ξ (slice B f)) d u)ᴴ := by
  induction d with
  | zero => exact (mask_positive T (ξ := ξ) (slice B (u 0))).1.eq.symm
  | succ n ih =>
    rw [backward,T.join,ih,chain,conjTranspose_mul,(mask_positive T _).1.eq]

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
