import EvenBareUniform
import LevelObservation
/-!
# Even cuts and exact face multiplicities for the thermal meshes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus SiteCut SiteCut.Positive
variable {B : Schedule} {s : Shape3} {r : ℝ}


def faces (s : Shape3) : ℝ :=
  3 * (max 1 s.1:ℕ) * (max 1 s.2.1:ℕ) * (max 1 s.2.2:ℕ)

theorem face_count (B : Schedule) (s : Shape3) (j : ℕ) :
    (Fintype.card (Place (site B s j)):ℝ) = faces s * (B.count j:ℝ)^3 := by
  have count (N : Shape) :
      (Fintype.card (Place N):ℝ) = (∏ i, ((N i).val:ℝ)) * 3 := by
    simp only [Place,Axis,Fintype.card_prod,Fintype.card_fin,Site,Fintype.card_pi,
      ZMod.card,Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat]
  rw [count]
  simp [Axis,Fin.prod_univ_three,site,Schedule.mesh,Schedule.side,faces]
  ring

theorem side_even (g : Grid A δ k m) (h : 4 ≤ g.scheme.H) (j n : ℕ) :
    ∃ t, (g.scheme.side j n).val = endIndex t + 1 := by
  have f : 4 ≤ g.scheme.count j := h.trans (Nat.le_mul_of_pos_right _ (pow_pos
    (lt_trans Nat.zero_lt_one g.scheme.grows) _))
  have a : 4 ≤ (g.scheme.side j n).val := f.trans (Nat.le_mul_of_pos_left _
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  have u : Even (g.scheme.side j n).val := (g.even j).mul_left _
  obtain ⟨t,p⟩ := u
  exact ⟨t-2,by unfold endIndex;omega⟩

theorem even_mesh (g : Grid A δ k m) (h : 4 ≤ g.scheme.H) (s : Shape3) (j : ℕ) :
    EvenBox (site g.scheme s j) := by
  intro i
  fin_cases i <;> exact side_even g h j _

#print axioms face_count
#print axioms side_even
#print axioms even_mesh

end YMCS.Level
