import WilsonContactLimit
/-!
# Nonvacuity on every sufficiently small cubic physical torus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def cube (h : ℕ+) : Shape := fun _ => 10*h

lemma cube_length (h : ℕ+) (i : Axis) : (cube h i).val = 10*h.val := by simp [cube]

lemma cube_even (h : ℕ+) : EvenBox (cube h) := by
  intro i
  have a := h.pos
  exact ⟨5*h.val-2,by rw [cube_length,endIndex]; omega⟩

lemma cube_room (h : ℕ+) : roomier (cube h) (2*h.val) := by
  intro i
  rw [cube_length]
  have a := h.pos
  omega

lemma cube_count (h : ℕ+) :
    Forest.count (cube h) ≤ 125*((2*h.val:ℕ):ℝ)^3 := by
  rw [Forest.count,Fintype.card_pi]
  simp only [ZMod.card,cube_length,Fin.prod_univ_three]
  push_cast
  exact le_of_eq (by ring)

theorem Periods.cubic (p : Periods l k t) (g : 0 < θ) (a : θ < 1) :
    ∃ (h : ℕ+) (r : ℝ), 0 < r ∧ ∀ z : ℝ, 0 < z → z ≤ r →
      Setup l (cube h) h.val (10*h.val/z) k t θ := by
  obtain ⟨h,d,m⟩ := ((eventually_gt_atTop 0).and (p 125)).exists
  let H : ℕ+ := ⟨h,d⟩
  obtain ⟨B,y⟩ := eventually_atTop.mp (m (cube H) (cube_even H)
    (cube_room H) (cube_count H) θ g a)
  refine ⟨H,10*(H.val:ℝ)/max 1 B,by positivity,?_⟩
  intro z u v
  apply y
  apply (le_max_right 1 B).trans
  rw [le_div_iff₀ u,mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < max 1 B)).mp v

#print axioms cube_length
#print axioms cube_even
#print axioms cube_room
#print axioms cube_count
#print axioms Periods.cubic
end YMCS.Torus.WilsonLoop.Profile
