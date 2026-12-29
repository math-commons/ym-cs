import StripCutWordRead
/-! Sew one word and a reflected word, with two nonempty free arcs. Calculate the exact height and operator order. -/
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
section
open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical MatrixOrder
open Bridge YMCS.Torus.Bridge.Strip
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {d m : ℕ}

def span (d m n : ℕ) := (d+1+n)+1+(d+1+m)
def size (d m n : ℕ) := m+n+2*(d+1)

lemma length_eq (d m n : ℕ) : size d (m+1) (n+1) = span d m n + 1 := by
  unfold size span
  omega

lemma size_pos (d m n : ℕ) : 0 < size d m n := by unfold size; omega

def sandwich (B : Type) [MeasurableSpace B] (u v : Tape A d) (m n : ℕ) :
    Mask (Patch A B (span d m n)) :=
  YMCS.Torus.Bridge.Strip.concat rfl
    (YMCS.Torus.Bridge.Strip.concat (n := n) rfl (forward B d v) .empty)
    (YMCS.Torus.Bridge.Strip.concat (n := m) rfl (backward B d u) .empty)

lemma read_sandwich (u v : Tape A d) (m n : ℕ) (z : Patch A B (span d m n)) :
    (sandwich B u v m n).f z =
    (∏ i, (v i).f (z.1 ⟨i.val,by unfold span; omega⟩)) *
    ∏ i, (u i).f (z.1 ⟨d+1+n+1+(d-i.val),by unfold span; omega⟩) := by
  simp only [sandwich,concat_eq,Mask.empty,mul_one,forward_read,backward_read,left,right]

end
section
variable {d : ℕ}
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

variable [DecidableEq I] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [ξ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem sandwich_value (u v : Tape A d) (m n : ℕ) :
    let P := fun f => T.value ξ (slice B f)
    T.value ξ (sandwich B u v m n) =
      T.heat ξ ^ (m+1) * (chain P d u)ᴴ * T.heat ξ ^ (n+1) * chain P d v := by
  dsimp only
  simp only [sandwich,T.join,T.powers,forward_value,backward_value,Matrix.mul_assoc]
end

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
