import DifferentiatedOrder

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

variable {d e : ℕ} {F G : Series J}

theorem starts_atom (m : J →₀ ℕ) (c : ℂ) :
    Starts (deg m) (atom m c) := by
  intro n h
  rw [readAtom,if_neg (by rintro rfl; exact (lt_irrefl _ h))]

theorem starts_scalar (m : J →₀ ℕ) {c : ℂ} (h : c ≠ 0 → d ≤ deg m) :
    Starts d (atom m c) := by
  by_cases a : c = 0
  · intro n _
    simp [readAtom,a]
  exact (starts_atom m c).smaller (h a)

theorem Starts.product (a : Starts d F) (b : Starts e G) :
    Starts (d+e) (F*G) := by
  apply starts_limit ((reconstruct F).mul_right G)
  intro i
  apply starts_limit ((reconstruct G).mul_left (atom i (entry i F)))
  intro j
  rw [atom_mul]
  apply starts_scalar
  intro k
  rw [degree_count,map_add,← degree_count,← degree_count]
  exact Nat.add_le_add (le_of_not_gt fun g => k (by rw [a i g,zero_mul]))
    (le_of_not_gt fun g => k (by rw [b j g,mul_zero]))

theorem starts_product {I : Type} (s : Finset I) {T : I → Series J}
    (a : ∀ i ∈ s, Starts d (T i)) : Starts (s.card*d) (∏ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert i s k ih =>
    rw [prod_insert k,card_insert_of_notMem k,Nat.succ_mul,add_comm]
    exact (a i (mem_insert_self _ _)).product (ih fun j b => a j (mem_insert_of_mem b))

end
end YMCS.Degrees
