import LoopStepFrequencyBands
/-!
# Embedding an integer range of transverse momenta in a fixed energy band
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Frequency

/-- Keep strict slack both in velocity and in the range of momenta. -/
theorem parameters {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ u v c d : ℝ, 2 * Real.pi < u ∧ u < v ∧ 0 < c ∧ c < d ∧
      a < u*c ∧ v*d < b := by
  obtain ⟨u,hu⟩ := exists_gt (2*Real.pi)
  have up : 0 < u := (by positivity : 0 < 2*Real.pi).trans hu
  have h : u < b*u/a := (lt_div_iff₀ ha).mpr (by
    rw [mul_comm u]; exact mul_lt_mul_of_pos_right hb up)
  obtain ⟨v,uv,vb⟩ := exists_between h
  have vp := up.trans uv
  have q : a/u < b/v := (div_lt_div_iff₀ up vp).mpr (by
    rw [mul_comm a]; exact (lt_div_iff₀ ha).mp vb)
  obtain ⟨c,ac,cb⟩ := exists_between q
  obtain ⟨d,cd,db⟩ := exists_between cb
  refine ⟨u,v,c,d,hu,uv,(div_pos ha up).trans ac,cd,?_,?_⟩
  · rw [mul_comm]; exact (div_lt_iff₀ up).mp ac
  · rw [mul_comm]; exact (lt_div_iff₀ vp).mp db

/-- A consecutive family of positive momenta in [cR,dR], each large enough
for the prescribed activity cutoff and repeated m times. -/
theorem packing {c d : ℝ} (hc : 0 < c) (hd : c < d) (C : ℝ) :
    ∃ m : ℕ, ∀ n₀ : ℕ, ∀ᶠ R : ℝ in atTop, ∃ (q : ℕ) (n : Fin q → ℕ),
      Function.Injective n ∧ C * R ≤ (q : ℝ) * m ∧
        ∀ i, n₀ ≤ n i ∧ c*R < n i ∧ (n i : ℝ) ≤ d*R := by
  let ε := (d-c)/2
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/ε)
  have mc : 2*C < (m:ℝ)*ε := (div_lt_iff₀ ep).mp hm
  refine ⟨m,fun n₀ => ?_⟩
  filter_upwards [eventually_ge_atTop ((n₀:ℝ)/c), eventually_ge_atTop (2/ε),
    eventually_ge_atTop (0:ℝ)] with R r h rp
  have rh := (div_le_iff₀ hc).mp r
  have eh := (div_le_iff₀ ep).mp h
  let q := ⌊ε*R⌋₊
  let n : Fin q → ℕ := fun i => ⌊c*R⌋₊ + 1 + i.val
  have low : ∀ i, c*R < (n i:ℝ) := by
    intro i
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (le_add_of_nonneg_right (by positivity))
  refine ⟨q,n,?_,?_,fun i => ⟨?_,low i,?_⟩⟩
  · intro i j hij
    exact Fin.ext (Nat.add_left_cancel hij)
  · have qbig : ε*R ≤ 2*(q:ℝ) := by
      unfold q
      nlinarith [Nat.lt_floor_add_one (ε*R)]
    nlinarith [mul_le_mul_of_nonneg_right qbig (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right mc.le rp]
  · have u : (n₀:ℝ) ≤ n i := by linarith [low i]
    exact_mod_cast u
  · have t : (i.val:ℝ) ≤ ε*R :=
      (Nat.cast_le.mpr i.isLt.le).trans (Nat.floor_le (mul_nonneg ep.le rp))
    simp only [n,Nat.cast_add,Nat.cast_one]
    unfold ε at t eh
    nlinarith [Nat.floor_le (mul_nonneg hc.le rp)]

end Frequency

end Step

#print axioms Step.Frequency.parameters
#print axioms Step.Frequency.packing

end YMCS.Torus.WilsonLoop.Time
