import CapSequence
/-!
# Every even initial mesh admits shrinking-cap replacement for all fixed aspect ratios
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open SiteCut
namespace Schedule
variable (B : Schedule)
def coupling (j : ℕ) := beta 1 (B.spacing j)
def lattice (s : Shape3) (j : ℕ) := (B.mesh j s).sides

lemma count_top : Tendsto B.count atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (two_pos.trans_le B.many))
    (tendsto_pow_atTop_atTop_of_one_lt B.grows)

lemma coupling_eq (j : ℕ) : B.coupling j = (4/B.R) * B.count j := by
  have p := B.pos
  rw [coupling,beta,spacing,mul_one]
  field_simp

lemma coupling_top : Tendsto B.coupling atTop atTop := by
  simp_rw [show B.coupling = fun j => (4/B.R) * B.count j from funext (B.coupling_eq)]
  exact (tendsto_natCast_atTop_atTop.comp B.count_top).const_mul_atTop
    (div_pos (by norm_num) B.pos)

lemma even_side (a : Even B.H) {j : ℕ} (v : 4 ≤ B.count j) (i : ℕ) :
    ∃ n, (B.side j i).val = endIndex n + 1 := by
  have e : Even (B.side j i).val := (a.mul_right (B.ell^j)).mul_left (max 1 i)
  have h : 4 ≤ (B.side j i).val := v.trans (Nat.le_mul_of_pos_left _
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  obtain ⟨m,d⟩ := e
  exact ⟨m-2,by unfold endIndex; omega⟩

lemma eventually_even (a : Even B.H) (s : Shape3) :
    ∀ᶠ j in atTop, EvenBox (B.lattice s j) := by
  filter_upwards [B.count_top.eventually (eventually_ge_atTop 4)] with i h
  intro d
  fin_cases d <;> exact B.even_side a h _

end Schedule

#print axioms Schedule.count_top
#print axioms Schedule.coupling_eq
#print axioms Schedule.coupling_top
#print axioms Schedule.even_side
#print axioms Schedule.eventually_even

end FiveBox
end YMCS.Marked.FiniteLevel
