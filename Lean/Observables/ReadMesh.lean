import ReadMeasure

/-!
# Four marks and two partition functions at the same spacing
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

def deficit (l d n : ℕ) (w : Mesh 1) :=
  1 - d * exp (Stress.panel w (l:ℤ) (full w n) (full w n) (full w n) -
    2 * Stress.panel w (l:ℤ) (unit w*n) (full w n) (full w n))

lemma short_time (n : ℕ) :
    Stress.tracks (fun w : Mesh 1 => w.a) BoxControl.fine (fun w => unit w*n) (unitSize n) := by
  have h := Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ) < 1/3)
  have j := h.mul_const (n:ℝ)
  rw [show (1:ℝ)/3*n=unitSize n by unfold unitSize;ring] at j
  exact j.congr fun w => by simp only [BoxControl.unit,Nat.cast_mul,mul_assoc]

lemma deficit_limit (f : Replicas.Profile l Z₀) (p : 0 < d) (q : 0 < n) :
    Tendsto (deficit l d n) BoxControl.fine
      (𝓝 (defect (reduced (Stress.rect Z₀) d) (unitSize n))) := by
  have g := BoxControl.positive q
  have i : 0 < unitSize n := by unfold unitSize; positivity
  have h := Stress.panel_limit (Q:=id) (M:=fun w => full w n) (J:=fun w => full w n)
    f BoxControl.shrinks g g (BoxControl.count_limit q) (BoxControl.count_limit q)
  have j := (h _ g _ (BoxControl.count_limit q)).sub ((h _ i _ (short_time n)).const_mul 2)
  rw [len_half] at j
  rw [reduced_defect _ p,defect,Exterior.loss,miss,sub_sub_cancel]
  exact ((j.rexp.const_mul (d:ℝ)).const_sub 1)

def Pass (l d n : ℕ) (J ε : ℝ) :=
  ∃ (x : StateWord) (H K γ : ℝ), let A := placedPair x x
    let B := placedPair (advance x 1) x
    Room A n ∧ Room B n ∧ 0 ≤ H ∧ 0 ≤ K ∧ 0 < γ ∧
    ∃ᶠ w in BoxControl.fine,
      deficit l d n w ≤ ε ∧
      ‖observation l A n n n univ w‖ + γ ≤ H^8 ∧
      ‖observation l B n n n univ w‖ + γ ≤ K^8 ∧
      charge J*(H+K)*ε + γ ≤
        dist (observation l A n n n {base} w) (observation l B n n n {base} w)

theorem Pass.limit (f : Replicas.Profile l Z₀) (p : 0 < d) (v : Pass l d n J ε) :
    defect (reduced (Stress.rect Z₀) d) (unitSize n) ≤ ε ∧ Signal l n J ε := by
  obtain ⟨x,H,K,γ,h,k,a,b,y,w⟩ := v
  have g := validPair x x
  have i := validPair (advance x 1) x
  have u := le_of_tendsto_of_frequently ((octet_limit l g h).norm.add_const γ)
    (w.mono fun _ z => z.2.1)
  have t := le_of_tendsto_of_frequently ((octet_limit l i k).norm.add_const γ)
    (w.mono fun _ z => z.2.2.1)
  have e := ge_of_tendsto_of_frequently
    ((view_limit l (inside g h h h) h.1 h.1 h.1).dist
      (view_limit l (inside i k k k) k.1 k.1 k.1)) (w.mono fun _ z => z.2.2.2)
  exact ⟨le_of_tendsto_of_frequently (deficit_limit f p h.1) (w.mono fun _ z => z.1),
    x,H,K,⟨h,a,lt_of_lt_of_le (lt_add_of_pos_right _ y) u⟩,
      ⟨k,b,lt_of_lt_of_le (lt_add_of_pos_right _ y) t⟩,
      lt_of_lt_of_le (lt_add_of_pos_right _ y) e⟩

#print axioms short_time
#print axioms deficit_limit
#print axioms Pass.limit

end YMCS.Marked.InfiniteBox.FiniteRead
