import WilsonSpacePlaceGeometric
/-!
# A uniform high momentum bound follows from continuity at the identity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    {K : ∀ i, A i → ℂ} {e v : ∀ i, A i} {L P : ℕ → ℝ}
    {m n : ℕ → ℤ}


def Tight (K : ∀ i, A i → ℂ) (e : ∀ i, A i) (L : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, tail (K i) (e i) (L i) R ≤ ε

def Steps (K : ∀ i, A i → ℂ) (e : ∀ i, A i) (L : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    ∀ j : ℤ, |(j:ℝ)| ≤ δ * L i → loss (K i) (j • e i) ≤ ε

def Positive (K : ∀ i, A i → ℂ) :=
  ∀ᶠ i in atTop, LinkRP.formPositive (fun x y => K i (x-y))

structure BoundedPower (K : ∀ i, A i → ℂ) : Prop where
  pos : Positive K
  budget : ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in atTop, (K i 0).re ≤ M

theorem Steps.tight (h : Steps K e L) (z : Positive K) (l : ∀ i, 0 < L i) :
    Tight K e L := by
  intro ε p
  obtain ⟨δ,d,w⟩ := h (ε/2) (by positivity)
  refine ⟨4/δ,by positivity,?_⟩
  filter_upwards [w,z] with i u y
  let m := ⌊δ * L i⌋₊ + 1
  have l₀ := l i
  have x : δ * L i < (m:ℝ) := by
    rw [show (m:ℝ) = ⌊δ * L i⌋₊ + (1:ℝ) by simp [m]]
    exact Nat.lt_floor_add_one _
  have r : 4 * L i ≤ m * (4/δ) := by
    rw [← mul_div_assoc,le_div_iff₀ d]
    linarith only [x]
  refine le_of_mul_le_mul_left ((tail_price y (e i) l₀ r).trans ?_)
    (by linarith [mul_pos d l₀] : 0 < (m:ℝ)/2)
  have q : (∑ j ∈ range m, loss (K i) (j • e i)) ≤ ∑ _j ∈ range m, ε/2 := by
    apply sum_le_sum
    intro j a
    have b : j ≤ ⌊δ * L i⌋₊ := Nat.le_of_lt_succ (mem_range.mp a)
    have g : |((j:ℤ):ℝ)| ≤ δ * L i := by
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr b).trans (Nat.floor_le (by positivity))
    simpa using u j g
  refine q.trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

#print axioms Tight
#print axioms Steps
#print axioms BoundedPower
#print axioms Steps.tight
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
