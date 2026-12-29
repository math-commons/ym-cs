import PlateauPairs
/-!
# Trace mass in weights below one half and stability under cooling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def small (x : ℝ) : ℝ := if x < 1/2 then x else 0

def Tail (X : ℕ → ℝ) (b : ℝ) :=
  ∃ s : ℝ, HasSum (fun j => small (X j)) s ∧ s ≤ b

lemma small_nn (p : 0 ≤ x) : 0 ≤ small x := by
  unfold small
  split <;> simp_all

lemma small_le (p : 0 ≤ x) : small x ≤ x := by
  unfold small
  split <;> simp_all

lemma small_spread (p : 0 ≤ x) : small x ≤ 4*spread 1 x := by
  rw [small,spread,rpow_one]
  split
  · have b : 1/4 ≤ (x-1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left b p]
  positivity

lemma summable_small (w : HeatList f X) : Summable (fun j => small (X j)) := by
  have y := (w.2.2 1 one_pos).summable
  simp only [rpow_one] at y
  exact Summable.of_nonneg_of_le (fun j => small_nn (w.1 j)) (fun j => small_le (w.1 j)) y

theorem Flat.discard (a : Flat f d B δ) (w : HeatList f X) (q : 3 ≤ B) :
    Tail X (16*δ) := by
  refine ⟨_,(summable_small w).hasSum,?_⟩
  have k := hasSum_le (fun i => small_spread (w.1 i))
    (summable_small w).hasSum ((spread_sum w one_pos).mul_left 4)
  linarith only [k,a.spread_total one_pos (by linarith)]

lemma Tail.mono (a : Tail X x) (v : x ≤ y) : Tail X y := by
  obtain ⟨b,g,h⟩ := a
  exact ⟨b,g,h.trans v⟩

lemma Tail.single (a : Tail X x) (w : ∀ j, 0 ≤ X j) (i : ℕ) : small (X i) ≤ x := by
  obtain ⟨b,g,h⟩ := a
  exact (le_hasSum g i (fun j _ => small_nn (w j))).trans h

lemma Flat.square_small (a : Flat f d B δ) (w : HeatList f X) (q : 3 ≤ B)
    (e : δ ≤ 1/128) (i : ℕ) : small (X i ^ 2) = (small (X i))^2 := by
  have p := w.1 i
  rcases lt_or_ge (X i) (1/2) with z|z
  · rw [small,if_pos (by nlinarith),small,if_pos z]
  have u := a.cluster w one_pos (by linarith) z
  rw [rpow_one] at u
  have y : 3/4 ≤ X i := by nlinarith
  rw [small,if_neg (by nlinarith),small,if_neg z.not_gt,zero_pow (by decide)]

#print axioms small_spread
#print axioms summable_small
#print axioms Flat.discard
#print axioms Tail.mono
#print axioms Tail.single
#print axioms Flat.square_small
end YMCS.Marked.FiniteLevel.Plateau
