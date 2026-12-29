import SplitLimit

/-!
# Unmarked counts and two comparisons on the common refinement meshes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

def countOn (l d a b c : ℕ) (w : Mesh 1) :=
  (2*Stress.panel w (l:ℤ) (unit w*a) (unit w*b) (unit w*c) -
    Stress.panel w (l:ℤ) (unit w*(2*a)) (unit w*b) (unit w*c) - log d)*d

lemma count_limit (f : Replicas.Profile l Z₀) (d : ℕ) (u : 0 < a) (v : 0 < b) (z : 0 < c) :
    Tendsto (countOn l d a b c) BoxControl.fine
      (𝓝 (Band.cost (Stress.rect Z₀) d (unitSize a) (unitSize b) (unitSize c))) := by
  have i : 0 < unitSize a := by unfold unitSize; positivity
  have j : 0 < unitSize b := by unfold unitSize; positivity
  have k : 0 < unitSize c := by unfold unitSize; positivity
  have h := Stress.panel_limit (Q:=id) (M:=fun w => unit w*b) (J:=fun w => unit w*c)
    f BoxControl.shrinks j k (short_time b) (short_time c)
  have m := h _ i _ (short_time a)
  have w := h _ (by unfold unitSize;positivity : 0 < unitSize (2*a)) _ (short_time (2*a))
  rw [size_double] at w
  exact ((((m.const_mul 2).sub w).sub_const (log d)).mul_const (d:ℝ))

def LimitsAt (l d n : ℕ) (b : ℝ) :=
  ∃ᶠ w in BoxControl.fine, -b ≤ countOn l d (2*n) n (2*n) w ∧
    -b ≤ countOn l d (2*n) (2*(2*n)) n w

lemma LimitsAt.sides (f : Replicas.Profile l Z₀) (p : 0 < n) (z : LimitsAt l d n ε) :
    Sides (Stress.rect Z₀) d (unitSize n) ε := by
  have i : 0 < 2*n := by omega
  have j : 0 < 2*(2*n) := by omega
  have u := ge_of_tendsto_of_frequently (count_limit f d i p i) (z.mono fun _ h => h.1)
  have v := ge_of_tendsto_of_frequently (count_limit f d i j p) (z.mono fun _ h => h.2)
  rw [size_double] at u
  rw [size_double (2*n),size_double] at v
  exact ⟨u,v⟩

lemma unit_side (n k : ℕ) : unitSize (2^k*n) = LimitRank.side (unitSize n) k := by
  unfold unitSize LimitRank.side
  push_cast
  ring

#print axioms count_limit
#print axioms LimitsAt.sides
#print axioms unit_side

end YMCS.Marked.InfiniteBox.FiniteRead
