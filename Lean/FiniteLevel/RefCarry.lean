import RefMatching
/-!
# Comparing two dressed words through a common sequence of coarse lattices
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


/-- The error is divided by a positive power of the physical mesh at its own scale. -/
structure Carry (f : ℕ → ℕ → ℝ) where
  C : ℝ
  q : ℝ
  ρ : ℝ
  C0 : 0 ≤ C
  q0 : 0 ≤ q
  ρ0 : 0 ≤ ρ
  q1 : q < 1
  ρ1 : ρ < 1
  initial : ∀ k, f k 0 ≤ C
  step : ∀ k j, j < k → f k (j+1) ≤ q * f k j + C * ρ^j

theorem Carry.decay {f : ℕ → ℕ → ℝ} (D : Carry f) :
    ∃ A t : ℝ, 0 ≤ A ∧ 0 ≤ t ∧ t < 1 ∧ ∀ k j, j ≤ k → f k j ≤ A*t^j := by
  obtain ⟨t,g,h⟩ := exists_between (max_lt D.q1 D.ρ1)
  have q := (le_max_left _ _).trans_lt g
  have r := (le_max_right _ _).trans_lt g
  have z := D.q0.trans q.le
  let A := max D.C (D.C/(t-D.q))
  have l : D.C ≤ A := le_max_left _ _
  have u : D.C ≤ A*(t-D.q) :=
    (div_le_iff₀ (sub_pos.mpr q)).mp (le_max_right _ _)
  refine ⟨A,t,D.C0.trans l,z,h,?_⟩
  intro k j
  induction j with
  | zero => exact fun _ => by simpa using (D.initial k).trans l
  | succ j ih =>
    intro b
    calc
      _ ≤ D.q*(A*t^j)+D.C*t^j :=
        (D.step k j b).trans (add_le_add (mul_le_mul_of_nonneg_left
          (ih (by omega)) D.q0) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ D.ρ0 r.le j) D.C0))
      _ ≤ D.q*(A*t^j)+(A*(t-D.q))*t^j :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right u (pow_nonneg z j))
      _ = _ := by ring

namespace Pattern
variable {r : ℕ} {P : Pattern r} (M : ℕ → Mesh P) (l : ℕ)

theorem transfer (b : Tendsto (fun k => (M k).coupling) atTop atTop)
    (v : ∀ᶠ k in atTop, Real.log (M k).coupling ≤ LocalDet.BulkFree.volume (M k).shape)
    {f : ℕ → ℕ → ℝ} (D : Carry f) {p : ℕ → ℝ} (s : Summable p)
    (u : comparison M l (fun k => f k k + p k)) :
    ∃ t : ℂ, Tendsto (reading M l) atTop (𝓝 t) := by
  obtain ⟨A,t,_,a,h,w⟩ := D.decay
  refine passage M l b v (p:=fun k => A*t^k+p k) ?_
    (((summable_geometric_of_lt_one a h).mul_left A).add s)
  unfold comparison at *
  filter_upwards [u] with k d
  exact d.trans (mul_le_mul_of_nonneg_right (add_le_add (w k k le_rfl) le_rfl)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end Pattern

#print axioms Carry.decay
#print axioms Pattern.transfer

end Reference
end YMCS.Torus.WilsonLoop.Time
