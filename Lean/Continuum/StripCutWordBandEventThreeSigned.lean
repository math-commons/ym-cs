import StripCutWordBandEventThreeWords
/-! Transfer the quadratic inequality to the original complex law and split the time intervals before optimizing the center. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

theorem three_signed (p : 0 ≤ β) (k : ℤ) (u v w : Word A B d)
    (m : ℕ) (r : 0 < s) (c : ℝ) :
    let M := fun (a b : Word A B d) => compareAt β k a b m s 0
    (speed s (M u v) - c*speed s (M u w))^2 ≤
      (M v v (2*s) - 2*c*M v w (2*s) + c^2*M w w (2*s)) * energy s (short β k u m s) := by
  have l (a b : Word A B d) := cross_limit p k a b m s
  have t (a b : Word A B d) : Tendsto (fun j => speed s (mixedEdge β k j a b m s))
      atTop (𝓝 (speed s (compareAt β k a b m s 0))) :=
    ((l a b _).sub (l a b _)).const_mul (s:ℝ)
  refine le_of_tendsto_of_tendsto (((t u v).sub ((t u w).const_mul c)).pow 2)
    ((((l v v (2*s)).sub ((l v w (2*s)).const_mul (2*c))).add ((l w w (2*s)).const_mul
      (c^2))).mul (energy_limit p k u m s)) (.of_forall fun j => ?_)
  exact three_words p k j u v w m r c

def cost (β : ℝ) (k : ℤ) (v w : Word A B d) (m s r : ℕ) :=
  (entryWord β k v w (m+(4*s-1-2*s)+2*r*s+2*r*s) (2*s)).re

lemma cost_eq (p : 0 ≤ β) (k : ℤ) (v w : Word A B d) (m s r : ℕ) :
    compareAt β k (place v (2*r*s) 0) (place w (2*r*s) 0) m s 0 (2*s) =
      cost β k v w m s r := by
  rw [compareAt,exact_place p k v w (Nat.zero_le _) (Nat.zero_le _)]
  simp only [cost,Nat.sub_zero,mul_zero,zero_mul,zero_add,add_zero]

theorem remove_blank (p : 0 ≤ β) (k : ℤ) (u v : Word A B d)
    (m r : ℕ) (z : 0 < s) (c : ℝ) :
    slopeAt β k u (m+2*r*s) s r v ^ 2 ≤
      (cost β k v v m s r - 2*c*cost β k v (blank A B d) m s r + c^2) *
        energy s (advanced β k u m s (2*r)) := by
  have e := three_signed p k (place u (2*r*s) (2*r*s)) (place v (2*r*s) 0)
    (place (blank A B d) (2*r*s) 0) m z c
  dsimp only at e
  have q : cost β k (blank A B d) (blank A B d) m s r = 1 := by
    unfold cost
    exact (congrArg Complex.re (blank_entry p k A B d _ _)).trans Complex.one_re
  rw [split_placement p,split_placement p,cost_eq p,cost_eq p,cost_eq p,q,mul_one,
    ← slopeAt,← slopeAt,blank_zero p k u _ _ z,mul_zero,sub_zero] at e
  rw [advanced_eq p]
  exact e

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
