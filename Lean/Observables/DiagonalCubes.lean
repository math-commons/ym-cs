import DiagonalRound

/-!
# Realization on exact increasing cubes with a common reference count
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

def exactCube (n j : ℕ) : Mesh 1 where
  a := 1/((j:ℝ)+2)
  pos := by positivity
  sides := cube ⟨(n+1)*(j+2),by positivity⟩
  counts := fun _ => le_trans (by omega : 2 ≤ j+2) (Nat.le_mul_of_pos_left _ (by omega))
  ref := ⟨j+2,by omega⟩
  ref_count := by dsimp;omega
  nearest := by
    change |1/((j:ℝ)+2)*((j+2:ℕ):ℝ)-1| ≤ _
    push_cast
    rw [one_div_mul_cancel (by positivity),sub_self,abs_zero]
    positivity

lemma exact_lengths (n j : ℕ) : lengths (exactCube n j) = fun _ => (n:ℝ)+1 := by
  funext i
  change 1/((j:ℝ)+2)*(((n+1)*(j+2):ℕ):ℝ) = _
  push_cast
  field_simp

lemma exact_comparable (J : ℕ → ℕ) :
    Comparable atTop (fun n => lengths (exactCube n (J n))) := by
  refine ⟨fun n => (n:ℝ)+1,1,one_pos,?_,Eventually.of_forall fun n i => ?_⟩
  · exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  dsimp only
  rw [exact_lengths,one_mul]
  exact ⟨le_rfl,le_rfl⟩

lemma exact_cutoff (a : ∀ i, 0 < δ i) :
    ∃ J : ℕ → ℕ, ∀ n j, J n ≤ j →
      (exactCube n j).a ≤ δ (indexBox (lengths (exactCube n j))) := by
  choose J h using fun n : ℕ => exists_nat_gt
    ((δ (indexBox (fun _ => (n:ℝ)+1)))⁻¹)
  refine ⟨J,fun n j q => ?_⟩
  rw [exact_lengths]
  change 1/((j:ℝ)+2) ≤ _
  have u := (h n).le.trans (Nat.cast_le.mpr q)
  rw [one_div,inv_le_comm₀ (by positivity) (a _)]
  exact u.trans (le_add_of_nonneg_right (by norm_num))

#print axioms exact_lengths
#print axioms exact_comparable
#print axioms exact_cutoff

end YMCS.Marked.InfiniteBox
