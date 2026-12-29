import LevelSize
/-!
# A fixed physical Wilson radius with even terminal counts at all refinements
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus YMCS.Torus.ObservationGrid
structure Grid (A δ : ℝ) (k m : ℕ) : Prop where
  level : 2 ≤ k
  dil : 1 < m
  small : 0 < δ
  range : 2 * δ ≤ u A k
  volume : (height A δ k:ℝ)^3 ≤ k

theorem grids (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m) :
    ∀ᶠ k : ℕ in atTop, Grid A δ k m := by
  filter_upwards [large ha hd,eventually_ge_atTop 2] with k h v
  exact ⟨v,hm,hd,h.1,h.2⟩

variable (g : Grid A δ k m)

def Grid.scheme : Schedule where
  R := 4*π*u A k/k
  H := height A δ k
  ell := m
  pos := by
    have h : 0 < k := by have := g.level; omega
    have v : 0 < u A k := lt_of_lt_of_le (mul_pos (by norm_num) g.small) g.range
    positivity
  many := (round g.small g.range).1
  grows := g.dil

include g in
theorem Grid.uniform : δ/2 ≤ ratio A δ k ∧ ratio A δ k ≤ δ :=
  ⟨(round g.small g.range).2.1,(round g.small g.range).2.2.1⟩

theorem Grid.even (j : ℕ) : Even (g.scheme.count j) := (height_even A δ k).mul_right _

theorem Grid.period {q : ℕ} (p : 0 < q) (j : ℕ) :
    (g.scheme.side j q).val = q * (height A δ k * m^j) :=
  g.scheme.side_exact j p

theorem Grid.coupling (j : ℕ) :
    beta 1 (g.scheme.spacing j) = k / (π * ratio A δ k) * (m:ℝ)^j := by
  have p : 0 < k := by have := g.level; omega
  have h : 0 < height A δ k := lt_of_lt_of_le (by decide) (round g.small g.range).1
  have q : 0 < m := zero_lt_one.trans g.dil
  have v : 0 < u A k := lt_of_lt_of_le (mul_pos (by norm_num) g.small) g.range
  unfold beta Schedule.spacing Schedule.count Grid.scheme ratio
  dsimp
  push_cast
  field_simp

def genuine (B : Schedule) (k j : ℕ) (s : Shape3) :=
  Z (B.mesh j s).sides (beta 1 (B.spacing j)) k

theorem logs (B : Schedule) (k j : ℕ) (s : Shape3) :
    B.logs k j s = log ‖genuine B k j s‖ := by
  have a : 0 ≤ beta 1 (B.spacing j) := by
    unfold beta
    have := B.spacing_pos j
    positivity
  have p := strict_trace (B.mesh j s).sides a k
  unfold genuine
  rw [p.1,Complex.norm_real,Real.norm_of_nonneg p.2.le]
  rfl

#print axioms grids
#print axioms Grid.uniform
#print axioms Grid.even
#print axioms Grid.period
#print axioms Grid.coupling
#print axioms logs

end YMCS.Level
