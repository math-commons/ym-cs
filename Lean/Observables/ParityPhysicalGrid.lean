import ParityBareStep
/-!
# A family with a fixed stopping grid and exactly placed insertions

Take r fixed. The two independent powers of l refine the separation
and the mesh in that order. The same stopping coupling serves all
these tests.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}


def separationIndex (r l : ℕ+) (u : ℕ) : ℕ+ := r * l^u

def meshIndex (l : ℕ+) (w : ℕ) := l.val^w - 1

def topCount (r : ℕ+) : ℕ+ := 16 * r

lemma mesh_count (r l : ℕ+) (u w : ℕ) :
    count (separationIndex r l u) (meshIndex l w) = l.val^(u+w) * (topCount r).val := by
  have e : 0 < l.val^w := pow_pos l.property _
  unfold count gap meshIndex separationIndex topCount
  rw [Nat.sub_add_cancel e,pow_add]
  change 8*(r.val*l.val^u)*(2*l.val^w) = _ * (16*r.val)
  ring

theorem fine_mesh (hl : 2 ≤ l.val) : Tendsto (meshIndex l) atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show 1 < l.val by omega)
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually (eventually_ge_atTop (n+1))] with w b
  unfold meshIndex
  change n+1 ≤ l.val^w at b
  omega

theorem short_separation (hl : 2 ≤ l.val) (r : ℕ+) :
    Tendsto (separationIndex r l) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(fine_mesh hl).eventually (eventually_ge_atTop n.val)] with u b
  change n.val ≤ r.val*l.val^u
  exact b.trans ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ r.property))

theorem exact_length (hL : 0 < L) (m : ℕ+) (j : ℕ) :
    Ward.Path.length ((obs m j hL).node 1) ((obs m j hL).node 0) = (gap j:ℝ) := by
  have h := large m j
  letI : NeZero (count m j) := ⟨by omega⟩
  have u : 2 * gap j ≤ count m j := by
    change 2 * gap j ≤ 8 * m.val * gap j
    have q : 2 ≤ 8 * m.val := le_trans (by decide : 2 ≤ (8:ℕ)) (Nat.le_mul_of_pos_right _ m.property)
    exact Nat.mul_le_mul_right (gap j) q
  rw [Ward.Path.length,sum_eq_single (2:Axis)]
  · change (((((count m j - (j+1):ℕ) : ZMod (count m j)) - ↑(j+1:ℕ)).valMinAbs).natAbs : ℝ) = _
    have e : count m j - (j+1) - (j+1) = count m j - gap j := by unfold gap; omega
    rw [← Nat.cast_sub (by unfold gap at h; omega),e,ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_natCast_of_lt (by unfold gap at *; omega),Nat.sub_sub_self (by omega),
      min_eq_right (by omega)]
  · intro i _ hi
    have k (i₀) : (obs m j hL).node i₀ i = 0 := if_neg hi
    simp [Ward.Path.offset,k]
  · simp

#print axioms mesh_count
#print axioms exact_length
end YMCS.Torus.ParityClover.Grid
end
