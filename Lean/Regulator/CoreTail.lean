import ScalarGerm
import FixedGrid
set_option autoImplicit false
open Finset Filter
open scoped Topology Classical
namespace YMCS.FixedSeries
noncomputable section
open AbsoluteSeries AbsoluteComposition Ward
variable {X : Type*} [Fintype X] {F : Series X} {u : X → ℝ} {c K : ℝ}
variable {ι : Type*} {L : Filter ι}

def finite (X : Type*) [Fintype X] (d : ℕ) := (range d).biUnion (Scalar.pool X)

lemma outside {d : ℕ} {m : X →₀ ℕ} (z : m ∉ finite X d) :
    d ≤ (slots m).card := by
  by_contra! h
  exact z (mem_biUnion.mpr ⟨_,mem_range.mpr h,Scalar.contains m⟩)

def mon (u : X → ℝ) (m : X →₀ ℕ) := ∏ z ∈ slots m, (u z.1:ℂ)
def piece (F : Series X) (u : X → ℝ) (m : X →₀ ℕ) := entry m F * mon u m
def cut (d : ℕ) (F : Series X) (u : X → ℝ) := ∑ m ∈ finite X d, piece F u m

omit [Fintype X]
lemma mono (_p : 0 ≤ c) (h : ∀ i, |u i| ≤ c) (m : X →₀ ℕ) :
    ‖mon u m‖ ≤ c^(slots m).card := by
  rw [mon,norm_prod,← prod_const]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by simpa using h i.1)

lemma total (p : 0 ≤ c) (q : c ≤ 1) (h : ∀ i, |u i| ≤ c) (F : Series X) :
    HasSum (piece F u) (Scalar.value F u) := by
  have s : Summable (piece F u) := by
    apply (absolute F).1.of_norm_bounded
    intro m
    rw [piece,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mono p h m).trans (pow_le_one₀ p q))
  exact s.hasSum

lemma bound (p : 0 ≤ c) (q : c ≤ 1) (h : ∀ i, |u i| ≤ c) (F : Series X) :
    ‖Scalar.value F u‖ ≤ ‖F‖ := by
  have x := total p q h F
  rw [← x.tsum_eq]
  refine (norm_tsum_le_tsum_norm x.summable.norm).trans
    ((x.summable.norm.tsum_le_tsum ?_ (absolute F).1).trans (absolute F).2)
  intro m
  rw [piece,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mono p h m).trans (pow_le_one₀ p q))

end
end YMCS.FixedSeries
