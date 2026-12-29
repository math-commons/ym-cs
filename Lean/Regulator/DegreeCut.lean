import ClassicalModel

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}

def deg (m : J →₀ ℕ) := (slots m).card

def twist (f : ℕ → ℝ) (F : Series J) :=
  ∑' m, atom m (↑(f (deg m)) * entry m F)

variable {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)

lemma sum_entry {M : Type*} [AddCommMonoid M] (c : M → ℂ) (h : Summable (fun i => ‖c i‖)) (m : M) :
    entry m (∑' i, atom i (c i)) = c m := by
  have a : Summable (fun i => atom i (c i)) :=
    Summable.of_norm_bounded h (fun i => by rw [norm_atom])
  have b := (projection m).hasSum a.hasSum
  change HasSum (fun i => entry m (atom i (c i))) (entry m (∑' i, atom i (c i))) at b
  rw [← b.tsum_eq,tsum_eq_single m]
  · simp [readAtom]
  · intro i hi
    simp [readAtom,hi]

include hf in
lemma twist_entry (F : Series J) (m : J →₀ ℕ) :
    entry m (twist f F) = ↑(f (deg m)) * entry m F := by
  have h : Summable (fun i => ‖(f (deg i):ℂ) * entry i F‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf _)) (absolute F).1
  exact sum_entry (fun i => (f (deg i):ℂ) * entry i F) h m

def select (P : ℕ → Prop) (F : Series J) := twist (fun n => if P n then 1 else 0) F

lemma select_entry (P : ℕ → Prop) (F : Series J) (m : J →₀ ℕ) :
    entry m (select P F) = if P (deg m) then entry m F else 0 := by
  unfold select
  rw [twist_entry (by intro n; split <;> simp)]
  split <;> simp

lemma select_bound (w : Weight (J →₀ ℕ)) (P : ℕ → Prop) (F : Series J) :
    cost w (select P F) ≤ cost w F := by
  apply (SpatialCost.converges w _).tsum_le_tsum _ (SpatialCost.converges w _)
  intro m
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos w m)
  rw [select_entry]
  split <;> simp

lemma same {F G : Series J} (h : ∀ m, entry m F = entry m G) : F = G := by
  apply (reconstruct F).unique
  simp_rw [h]
  exact reconstruct _

def fromDegree (d : ℕ) := select (J := J) (d ≤ ·)
def degreePart (d : ℕ) := select (J := J) (· = d)

theorem whole (F : Series J) : fromDegree 0 F = F := by
  apply same
  intro m
  simp [fromDegree,select_entry]

theorem split_off (F : Series J) (d : ℕ) :
    fromDegree d F = degreePart d F + fromDegree (d+1) F := by
  apply same
  intro m
  rw [AbsoluteSeries.add]
  rcases lt_trichotomy (deg m) d with h|h|h
  · simp [fromDegree,degreePart,select_entry,h.ne,h.not_ge,h.not_gt]
  · simp [fromDegree,degreePart,select_entry,h]
  · simp [fromDegree,degreePart,select_entry,h.le,h.ne',h.not_ge]

lemma low_zero (d : ℕ) (F : Series J) {m : J →₀ ℕ} (h : deg m < d) :
    entry m (fromDegree d F) = 0 := by simp [fromDegree,select_entry,h.not_ge]

end
end YMCS.Degrees
