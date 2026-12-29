import SingleContinue

/-!
# Both cyclic uses of a common square bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

variable {G : ι → Box} {v : ι → ℝ}

structure Family (U : Ultrafilter ι) (G : ι → Box) (p : ℕ) : Prop where
  tr : ∀ i, Trace (G i)
  degree_pos : 0 < p
  small : ∀ i, seed (G i) p < 1
  limit : Tendsto (fun i => seed (G i) p) (U:Filter ι) (𝓝 0)

lemma Family.bound (a : Family U G p) (i : ι)
    (q : 1/4 ≤ t) (m : 1/2 ≤ x) (n : 1/2 ≤ y) (u : t ≤ L) (k : x ≤ L) (w : y ≤ L) :
    adjusted (G i) t x y ≤ 128 * log p * (L*L*L) := by
  have c := a.tr i
  have l : 1 ≤ (p:ℝ) := by exact_mod_cast a.degree_pos
  have dt : 0 < t := by linarith
  have dx : 0 < x := by linarith
  have dy : 0 < y := by linarith
  have b : 64 * price (G i) ≤ 128 * log p := by
    linarith only [price_bound c a.degree_pos (a.small i)]
  refine (adjusted_upper c q m n).trans (mul_le_mul b ?_ (by positivity)
    (mul_nonneg (by norm_num) (log_nonneg l)))
  have dl := dt.le.trans u
  exact mul_le_mul (mul_le_mul u k dx.le dl) w dy.le (mul_nonneg dl dl)

def alongX (G : ι → Box) (v : ι → ℝ) := fun i t x => adjusted (G i) t x (v i)
def alongY (G : ι → Box) (v : ι → ℝ) := fun i t y => adjusted (G i) t (v i) y

theorem Family.linesX (a : Family U G p) (d : ∀ i, v i ∈ Set.Icc (1/2) L) :
    Lines U L (alongX G v) := by
  have e i := adjusted_trace (a.tr i)
  have j (i) : 0 < v i := lt_of_lt_of_le (by norm_num) (d i).1
  constructor
  · exact fun i _ k => (e i).lists k (j i)
  · intro i t k
    obtain ⟨X,h⟩ := (e i).lists (j i) k
    refine ⟨X,h.1,h.2.1,fun s b => ?_⟩
    rw [alongX,← (e i).turn b (j i) k]
    exact h.2.2 _ b
  intro t m
  let M := max L t
  refine ⟨128 * log p * (M*M*M),Eventually.of_forall fun i x u => ?_⟩
  rw [alongX,(e i).turn (by linarith : 0 < t)
    ((by norm_num : (0:ℝ) < 1/4).trans u.1) (j i), (e i).turn (j i)
    (by linarith : 0 < t) ((by norm_num : (0:ℝ) < 1/4).trans u.1)]
  exact a.bound i u.1.le (d i).1 m.le (u.2.le.trans (le_max_left L t))
    ((d i).2.trans (le_max_left L t)) (le_max_right L t)

theorem Family.linesY (a : Family U G p) (d : ∀ i, v i ∈ Set.Icc (1/2) L) :
    Lines U L (alongY G v) := by
  have e i := adjusted_trace (a.tr i)
  have j (i) : 0 < v i := lt_of_lt_of_le (by norm_num) (d i).1
  constructor
  · exact fun i _ k => (e i).lists (j i) k
  · intro i t k
    obtain ⟨X,h⟩ := (e i).lists k (j i)
    refine ⟨X,h.1,h.2.1,fun s b => ?_⟩
    rw [alongY,(e i).turn k (j i) b]
    exact h.2.2 _ b
  intro t m
  let M := max L t
  refine ⟨128 * log p * (M*M*M),Eventually.of_forall fun i y u => ?_⟩
  rw [alongY,(e i).turn (by linarith : 0 < t) (j i) ((by norm_num : (0:ℝ) < 1/4).trans u.1)]
  exact a.bound i u.1.le m.le (d i).1 (u.2.le.trans (le_max_left L t))
    (le_max_right L t) ((d i).2.trans (le_max_left L t))

#print axioms Family.bound
#print axioms Family.linesX
#print axioms Family.linesY

end YMCS.Five.Exterior.OneSquare
