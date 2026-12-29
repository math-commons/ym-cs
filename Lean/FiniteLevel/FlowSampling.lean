import FlowRecovery
/-!
# A finite rational grid resolving curvature on every fixed aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def bins (n m j : ℕ) := ⌈((j:ℝ)+1) * size n m j ^ 2⌉₊

def point (q i : ℕ) := 1 + (i:ℝ)/q

lemma bins_pos (n m j : ℕ) : 0 < bins n m j :=
  Nat.ceil_pos.mpr (mul_pos (by positivity) (pow_pos (size_pos _ _ _) _))

lemma point_mem {q i : ℕ} (v : 0 < q) (h : i ≤ q) :
    point q i ∈ Set.Icc (1:ℝ) 2 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast v
  have c : (i:ℝ) ≤ q := by exact_mod_cast h
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith [(div_le_one p).mpr c]⟩

theorem resolution (h : x ∈ Set.Icc (1:ℝ) 2) (n m j : ℕ) :
    ∃ i ≤ bins n m j,
      size n m j ^ 2 * |point (bins n m j) i - x| ≤ 1/((j:ℝ)+1) := by
  let q := bins n m j
  have p : 0 < (q:ℝ) := by exact_mod_cast bins_pos n m j
  have a : 0 ≤ x-1 := sub_nonneg.mpr h.1
  have b : x-1 ≤ 1 := by linarith [h.2]
  have w := mul_le_of_le_one_left p.le b
  refine ⟨⌊(x-1)*q⌋₊,Nat.floor_le_of_le w,?_⟩
  have t := Nat.floor_le (mul_nonneg a p.le)
  have u := Nat.lt_floor_add_one ((x-1)*q)
  have g : |point q ⌊(x-1)*q⌋₊ - x| ≤ 1/q := by
    rw [point,abs_le]
    generalize ⌊(x-1)*q⌋₊ = i at t u ⊢
    constructor <;> field_simp <;> linarith
  have e : ((j:ℝ)+1) * size n m j ^ 2 ≤ q := Nat.le_ceil _
  refine (mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans ?_
  field_simp
  rwa [mul_comm]

#print axioms bins_pos
#print axioms point_mem
#print axioms resolution

end YMCS.Marked.FiniteLevel.Flow
