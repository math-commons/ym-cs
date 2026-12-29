import PackStable
/-!
# Equivalent criteria after collecting the exponent labels
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
variable {l : ℕ} {c : Free.Span}

theorem partition (o : 0 < r) (a : threshold r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r :=
  (trigger o a).partition_iff ((Arc.height_pos _ _).trans_le a)

theorem wall (o : 0 < r) (a : threshold r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r :=
  (trigger o a).wall_iff ((Arc.height_pos _ _).trans_le a)

theorem criterion (o : 0 < r) (a : threshold r ≤ n) :
    Arc.either l r n ↔ ThermalBound.Scalar l r := by
  rw [Arc.either,partition o a,wall o a,or_self]

theorem plane (o : 0 < r) (a : threshold r ≤ n) (u : Arc.either l r n) : Constructed l :=
  construct ((criterion o a).mp u)

theorem gap (o : 0 < r) (a : threshold r ≤ n) (u : Arc.either l r n)
    (v : LocalPair.signal l c m) : GapAt l r := v.gap ((criterion o a).mp u)

theorem failure (o : 0 < r) (a : threshold r ≤ n) (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ¬ pairBound l n m j (testPrice r) ∧
      ¬ Wall.wins l n m j (1/testPrice r) := by
  apply Eventually.and
  · exact not_frequently.mp fun g => u ((partition o a).mp ⟨m,g⟩)
  exact not_frequently.mp fun g => u ((wall o a).mp ⟨m,g⟩)

#print axioms partition
#print axioms wall
#print axioms criterion
#print axioms plane
#print axioms gap
#print axioms failure
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
