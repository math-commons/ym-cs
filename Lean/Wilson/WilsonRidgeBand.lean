import WilsonRidgeClass
/-!
# Uniform control on compact subintervals of the open time circle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


def inter (S : ℕ) (δ : ℝ) (i : ℤ) := δ ≤ (i:ℝ) / S ∧ (i:ℝ) / S ≤ 1-δ

variable {δ : ℝ} {i : ℤ}

lemma inter.bounds (p : 0 < S) (d : 0 < δ) (x : inter S δ i) : 0 < i ∧ i < S := by
  have z : 0 < (S:ℝ) := by positivity
  have a : 0 < (i:ℝ) / S := d.trans_le x.1
  have b : (i:ℝ) / S < 1 := x.2.trans_lt (by linarith)
  exact ⟨by exact_mod_cast (div_pos_iff_of_pos_right z).mp a,
    by exact_mod_cast (div_lt_one z).mp b⟩

lemma inter.turn (p : 0 < S) (x : inter S δ i) : inter S δ (S-i) := by
  have z : 0 < (S:ℝ) := by positivity
  unfold inter
  rw [Int.cast_sub,Int.cast_natCast,sub_div,div_self z.ne']
  constructor <;> linarith only [x.1,x.2]

lemma Cool.near_of (q : Cool S θ v) (d : 0 < δ) (x : inter S δ i)
    (small : 2*i ≤ S) : v i ≤ modulus θ δ := by
  have a := (x.bounds q.period d).1
  have b := q.near i.toNat (by omega)
  rw [Int.toNat_of_nonneg a.le] at b
  refine b.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold zoom; positivity)
    ?_ q.power.le) (by positivity))
  rw [zoom,div_le_div_iff₀ (by positivity) d,one_mul]
  have p := q.period
  have y := (le_div_iff₀ (by positivity : (0:ℝ) < S)).mp x.1
  rw [show (i.toNat:ℝ)=i by exact_mod_cast (Int.toNat_of_nonneg a.le)]
  linarith only [y]

theorem Cool.bounded (q : Cool S θ v) (d : 0 < δ) (x : inter S δ i) : v i ≤ modulus θ δ := by
  by_cases b : 2*i ≤ S
  · exact q.near_of d x b
  rw [← q.turn i]
  exact q.near_of d (x.turn q.period) (by omega)

#print axioms inter.bounds
#print axioms inter.turn
#print axioms Cool.near_of
#print axioms Cool.bounded
end YMCS.Torus.WilsonLoop.Profile
