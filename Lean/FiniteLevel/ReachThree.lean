import ReachContinue
/-!
# Build the two ground-energy subtractions in cyclic order
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

open Arc Bridge
def Tiny (F : Box) (r : ℕ) (x y : ℝ) :=
  OneSquare.score (fun t => F t x y) (r+1) 1 ≤ (1/128:ℝ)^(r+1)

lemma sites (a : Trace F) (g : 4 ≤ R) (u : Strip F r 1 (precision r R))
    (v : Strip F r R (precision r R)) :
    Tiny F r 1 1 ∧ Tiny F r 1 R ∧ Tiny F r R R := by
  have s : Tiny F r 1 1 := (u 1 le_rfl (by norm_num)).trans
    ((exp_le_exp.mpr (neg_le_neg (precision_ge _ g))).trans_eq (target_eq _))
  obtain ⟨b,c⟩ := center a le_rfl s
  have q := far a le_rfl g c u
  have i : 1 ≤ R := by linarith
  obtain ⟨d,e⟩ := center a i q
  exact ⟨s,q,far a i g e v⟩

lemma segment (a : Trace F) (g : 4 ≤ R) (i : 1 ≤ x) (j : 1 ≤ y)
    (k : Tiny F r x y) : F 1 x y - F R x y / R ≤ Bridge.ceiling r := by
  obtain ⟨X,w⟩ := a.lists (one_pos.trans_le i) (one_pos.trans_le j)
  have b := log_le_log (one_pos.trans_le (mass_one (thermal_list w one_pos))) (read_mass w k)
  rw [log_mass w one_pos,one_mul] at b
  have m : 0 < R := by linarith
  have v : log (X 0) ≤ F R x y / R := (le_div_iff₀' m).mpr (log_mass_nn w m)
  exact (sub_le_sub_left v _).trans b

theorem telescope (a : Trace F) (g : 4 ≤ R) (u : Strip F r 1 (precision r R))
    (v : Strip F r R (precision r R)) :
    Bridge.Chain (F 1 1 1) (F 1 1 R) (F 1 R R) (F R R R) R (Bridge.ceiling r) := by
  obtain ⟨q,p,z⟩ := sites a g u v
  have i : 1 ≤ R := by linarith
  have h : 0 < R := by linarith
  have b := segment a g le_rfl le_rfl q
  have d := segment a g le_rfl i p
  rw [a.turn h one_pos one_pos,a.turn one_pos h one_pos] at b
  rw [a.turn h one_pos h,a.turn h h one_pos] at d
  exact ⟨b,d,segment a g i i z⟩

#print axioms sites
#print axioms segment
#print axioms telescope
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
