import JointGrowing
/-!
# Combining the collective and ordinary heat-list criteria
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion

def chosen (r : ℕ) := min (Pack.threshold r) (threshold r)

lemma chosen_le (r : ℕ) : chosen r + 1 ≤ 2^106 * (r+1)^8 :=
  le_trans (Nat.add_le_add_right (min_le_right _ _) _) (polynomial r)

theorem partition (o : 0 < r) (g : chosen r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r := by
  rcases min_le_iff.mp g with z|z
  · exact Pack.partition o z
  exact partition_iff o z

theorem wall (o : 0 < r) (g : chosen r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r := by
  rcases min_le_iff.mp g with z|z
  · exact Pack.wall o z
  exact wall_iff o z

theorem combined (o : 0 < r) (g : chosen r ≤ n) :
    Arc.either l r n ↔ ThermalBound.Scalar l r := by
  rw [Arc.either, partition o g,wall o g,or_self]

theorem plane (o : 0 < r) (g : chosen r ≤ n) (w : Arc.either l r n) :
    Constructed l := construct ((combined o g).mp w)

theorem gap {c : Free.Span} (o : 0 < r) (g : chosen r ≤ n) (w : Arc.either l r n)
    (a : LocalPair.signal l c m) : GapAt l r :=
  a.gap ((combined o g).mp w)

theorem failure (o : 0 < r) (a : chosen r ≤ n) (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ¬ pairBound l n m j (testPrice r) ∧
      ¬ Wall.wins l n m j (1/testPrice r) := by
  apply Eventually.and
  · exact not_frequently.mp fun g => u ((partition o a).mp ⟨m,g⟩)
  exact not_frequently.mp fun g => u ((wall o a).mp ⟨m,g⟩)

#print axioms chosen_le
#print axioms partition
#print axioms wall
#print axioms combined
#print axioms plane
#print axioms gap
#print axioms failure
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
