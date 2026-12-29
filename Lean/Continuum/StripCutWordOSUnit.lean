import StripCutWordOSOrigin
/-! On the signed regulator the norm of every boundary vector is at most one, including words whose length diverges. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}

lemma state_bound (v : Outer Z φ A.data) (s : StrictMono φ)
    (l : Tendsto L atTop atTop) (u : UnitDiagonal Z L h) (x : Point A) :
    ‖state x‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [state_energy,one_pow]
  have p := add_pos x.pos x.pos
  refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (v _ p x.label x.label)) ?_
  filter_upwards [(l.comp s.tendsto_atTop).eventually (eventually_gt_atTop
    (x.time+x.time+2*h))] with i a
  exact u _ _ p (lt_sub_iff_add_lt.mpr a) _

theorem origin_bound (v : Outer Z φ A.data) (s : StrictMono φ)
    (l : Tendsto L atTop atTop) (u : UnitDiagonal Z L h) (i : ℕ) :
    ‖origin A i‖ ≤ 1 :=
  le_of_tendsto (origin_limit A i).norm (.of_forall fun _ => state_bound v s l u _)

theorem word_criterion (w : Iter g k U h μ σ φ Z A.data)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Excited A ∧ Gap A m ↔ Signal g k U h σ φ ∧ Triples g k U h σ φ m := by
  rw [excited_iff,gap_iff,w.both l p]

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
