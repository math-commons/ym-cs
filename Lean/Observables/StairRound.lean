import TrialWindowIntegrated

/-!
# Rounding the first heat moment from the third moment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

def halfCount (x : ℝ) : ℝ := if 1/2 ≤ x then 1 else 0

lemma rounded (u : 0 ≤ x) (b : x ≤ 1) :
    |halfCount x - x| ≤ 4/3 * (x-x^3) := by
  unfold halfCount
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr b)]
    have a : 3/4 ≤ x*(1+x) := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
  next h =>
    rw [zero_sub,abs_neg,abs_of_nonneg u]
    have a : x^2 ≤ 1/4 := by nlinarith
    linarith only [mul_nonneg u (sub_nonneg.mpr a)]

lemma half_sum (a : Antitone X) (p : Summable X) :
    ∃ d : ℕ, HasSum (fun i => halfCount (X i)) (d:ℝ) := by
  have l : ∃ i, X i < 1/2 :=
    (p.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  let d := Nat.find l
  have eq (i) : i < d ↔ 1/2 ≤ X i :=
    ⟨fun h => le_of_not_gt (Nat.find_min l h),fun h => lt_of_not_ge fun e =>
      (not_lt_of_ge h) (lt_of_le_of_lt (a e) (Nat.find_spec l))⟩
  have b : ∀ i ∉ range d, halfCount (X i) = 0 := fun i h => by
    simp only [halfCount,← eq,if_neg (mt mem_range.mpr h)]
  have c : HasSum (fun i => halfCount (X i)) (∑ i ∈ range d, halfCount (X i)) :=
    hasSum_sum_of_ne_finset_zero b
  have e : ∑ i ∈ range d, halfCount (X i) = (d:ℝ) := by
    calc
      _ = ∑ _i ∈ range d, (1:ℝ) := sum_congr rfl fun i h => if_pos ((eq i).mp (mem_range.mp h))
      _ = _ := by simp
  exact ⟨d,e ▸ c⟩

theorem heat_round (a : Antitone X) (p : ∀ i, 0 ≤ X i) (q : X 0 ≤ 1)
    (s : HasSum X x) (t : HasSum (fun i => (X i)^3) y) :
    ∃ d : ℕ, |(d:ℝ)-x| ≤ 4/3 * (x-y) := by
  obtain ⟨d,k⟩ := half_sum a s.summable
  have v (i : ℕ) := abs_le.mp (rounded (p i) ((a (Nat.zero_le i)).trans q))
  have m := (s.sub t).mul_left (4/3)
  exact ⟨d,abs_le.mpr ⟨hasSum_le (fun i => (v i).1) m.neg (k.sub s),
    hasSum_le (fun i => (v i).2) (k.sub s) m⟩⟩

#print axioms rounded
#print axioms half_sum
#print axioms heat_round

end YMCS.Five.Exterior.Slab.AlongTime.Window
