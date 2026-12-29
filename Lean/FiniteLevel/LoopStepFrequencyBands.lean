import LoopStepSpatialClosure
/-!
# Disjoint frequency windows at one transverse momentum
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
open scoped ComplexInnerProductSpace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint spectral subspaces and the consequence of a positive high-momentum
density on every interval strictly above unit speed. The integer label n
corresponds to transverse momentum 2πn, hence the threshold 2π. -/
structure Bands where
  mode : ℕ → Submodule ℂ H
  window : ℝ → ℝ → Submodule ℂ H
  mono : ∀ {a b c d}, a ≤ c → d ≤ b → window c d ≤ window a b
  separate : ∀ {a b c d}, b < c → ∀ {x}, x ∈ window a b →
    ∀ {y}, y ∈ window c d → ⟪x,y⟫ = 0
  orthogonal : ∀ {i j}, i ≠ j → ∀ {x}, x ∈ mode i → ∀ {y}, y ∈ mode j → ⟪x,y⟫ = 0
  active : ∀ {u v : ℝ}, 2 * Real.pi < u → u < v →
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ mode n, x ∈ window (u*n) (v*n) ∧ x ≠ 0

namespace Bands
variable {H} (A : Bands H)

/-- At one large momentum there are arbitrarily many mutually orthogonal
states inside any fixed interval of velocities above 1. -/
theorem multiplicity (m : ℕ) {u v : ℝ} (hu : 2 * Real.pi < u) (hv : u < v) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Fin m → H,
      (∀ j, f j ∈ A.mode n ∧ f j ∈ A.window (u*n) (v*n) ∧ f j ≠ 0) ∧
        Pairwise fun i j => ⟪f i,f j⟫ = 0 := by
  induction m generalizing u with
  | zero =>
    exact Eventually.of_forall fun _ =>
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨w,huw,hwv⟩ := exists_between hv
    obtain ⟨z,hwz,hzv⟩ := exists_between hwv
    filter_upwards [A.active hu huw, ih (hu.trans (huw.trans hwz)) hzv,
      eventually_gt_atTop (0 : ℕ)] with n h f hn
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨x,xm,xw,xn⟩ := h
    obtain ⟨f,hf,fo⟩ := f
    have ex : ∀ i, ⟪x, f i⟫ = 0 :=
      fun i => A.separate (mul_lt_mul_of_pos_right hwz np) xw (hf i).2.1
    refine ⟨Fin.cons x f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨xm,A.mono le_rfl (mul_le_mul_of_nonneg_right hwv.le np.le) xw,xn⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(hf i).1,A.mono (mul_le_mul_of_nonneg_right (huw.trans hwz).le np.le)
          le_rfl (hf i).2.1,(hf i).2.2⟩
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (e rfl).elim
      · simpa only [Fin.cons_zero,Fin.cons_succ] using ex _
      · simpa only [Fin.cons_zero,Fin.cons_succ] using inner_eq_zero_symm.mp (ex _)
      · simp only [Fin.cons_succ]
        exact fo (fun h => e (congrArg Fin.succ h))

end Bands
end Frequency

end Step

#print axioms Step.Frequency.Bands.multiplicity

end YMCS.Torus.WilsonLoop.Time
