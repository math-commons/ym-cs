import LoopMarkedLogPull
import SeriesGerm

/-!
# Deleting sets of slots before and after an absolutely convergent Taylor evaluation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

def retain (P : (J →₀ ℕ) → Prop) (F : Series J) : Series J :=
  ∑' n, atom n (if P n then entry n F else 0)

lemma retain_entry (P : (J →₀ ℕ) → Prop) (F : Series J) (n : J →₀ ℕ) :
    entry n (retain P F) = if P n then entry n F else 0 := by
  refine Degrees.sum_entry _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    (absolute F).1) _
  split <;> simp

lemma retain_price (P : (J →₀ ℕ) → Prop) (W : Weight (J →₀ ℕ)) (F : Series J) :
    cost W (retain P F) ≤ cost W F := by
  apply (SpatialCost.converges W _).tsum_le_tsum _ (SpatialCost.converges W _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos _ _)
  rw [retain_entry]; split <;> simp

def disk (x : J → ℂ) : Prop := ∀ j, ‖x j‖ ≤ 1

def ev (x : J → ℂ) (F : Series J) := ∑' n, Occurrence.power x n * entry n F

lemma ev_eq (x : J → ℂ) (hx : disk x) (F : Series J) :
    ev x F = evaluate (character x hx) F := rfl

def mask (A : Set J) (x : J → ℂ) := fun j => if j ∈ A then (0:ℂ) else x j

lemma mask_disk (A : Set J) {x : J → ℂ} (hx : disk x) : disk (mask A x) := by
  intro j
  unfold mask
  split
  · simp
  exact hx j

lemma mask_union (A B : Set J) (x : J → ℂ) :
    mask (A ∪ B) x = mask B (mask A x) := by
  funext j
  by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [mask,a,b]

def misses (A : Set J) (n : J →₀ ℕ) := ∀ j ∈ n.support, j ∉ A
def cut (A : Set J) (F : Series J) := retain (misses A) F
def touch (A : Set J) (F : Series J) := F - cut A F

lemma touch_entry (A : Set J) (F : Series J) (n : J →₀ ℕ) :
    entry n (touch A F) = if misses A n then 0 else entry n F := by
  have eq : entry n (touch A F) = entry n F - entry n (cut A F) := map_sub (projection n) _ _
  rw [eq,cut,retain_entry]
  split <;> simp

lemma ev_cut (A : Set J) (x : J → ℂ) (F : Series J) :
    ev x (cut A F) = ev (mask A x) F := by
  apply tsum_congr
  intro n
  rw [cut,retain_entry]
  split
  · rename_i h
    congr 1
    unfold Occurrence.power Finsupp.prod
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [mask,h j hj]
  rename_i h
  unfold misses at h
  push Not at h
  obtain ⟨j,hj,h'⟩ := h
  have e : Occurrence.power (mask A x) n = 0 :=
    Finset.prod_eq_zero hj (by simp [mask,h',zero_pow (Finsupp.mem_support_iff.mp hj)])
  rw [e,zero_mul,mul_zero]

lemma ev_touch (A : Set J) (x : J → ℂ) (hx : disk x) (F : Series J) :
    ev x (touch A F) = ev x F - ev (mask A x) F := by
  rw [touch,← ev_cut,ev_eq x hx,ev_eq x hx,ev_eq x hx,map_sub]

#print axioms retain_entry
#print axioms retain_price
#print axioms touch_entry
#print axioms ev_cut
#print axioms ev_touch
end YMCS.Torus.WilsonLoop.Marked
