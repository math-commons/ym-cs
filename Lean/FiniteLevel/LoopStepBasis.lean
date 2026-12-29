import LoopStepJacobi
import LoopTimeInsertion
/-!
# Pure single-contour Wilson systems have a complete explicit character basis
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
open Charge Transfer
variable {S : Grid.Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model S E} {i : ℕ}

namespace Haar

theorem orthonormal (u : Haar A i) : Orthonormal ℂ (modeVector A i) := by
  let v : Transfer.support A.flow := ⟨A.vacuum,invariant_mem A.flow A.fixed⟩
  refine ⟨fun n => (u.norm_mode n v).trans A.vacuum_unit,fun m n h => ?_⟩
  exact (u.paired m n v v).trans (if_neg h)

theorem diagonal (u : Haar A i) {t : ℝ≥0} (p : 0 < t) (m : ℕ) :
    A.flow.T t (modeVector A i m) = if m = 0 then A.vacuum else 0 := by
  cases m with
  | zero => rw [mode_zero,A.fixed,if_pos rfl]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    exact u.no_return m ⟨_,invariant_mem _ A.fixed⟩ p

abbrev orbit (A : Model S E) (i : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (modeVector A i))

lemma in_orbit (A : Model S E) (i n : ℕ) : modeVector A i n ∈ orbit A i :=
  Submodule.subset_span ⟨n,rfl⟩

lemma act (A : Model S E) (i : ℕ) :
    orbit A i ≤ (orbit A i).comap (A.M i).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  change A.M i (modeVector A i n) ∈ orbit A i
  cases n with
  | zero =>
    rw [mode_zero,first_step]
    exact (orbit A i).smul_mem _ (in_orbit A i 1)
  | succ n =>
    change A.M i (modeOp A i (n+1) A.vacuum) ∈ orbit A i
    rw [jacobi]
    exact (orbit A i).smul_mem _ ((orbit A i).add_mem (in_orbit A i n) (in_orbit A i (n+2)))

lemma move (u : Haar A i) (t : ℝ≥0) :
    orbit A i ≤ (orbit A i).comap (A.flow.T t).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  change A.flow.T t (modeVector A i n) ∈ orbit A i
  rcases eq_or_ne t 0 with h|h
  · rw [h,A.flow.start]
    exact in_orbit A i n
  rw [u.diagonal (pos_of_ne_zero h)]
  split
  · exact (mode_zero A i) ▸ in_orbit A i 0
  exact Submodule.zero_mem _

theorem total (u : Haar A i) (a : ∀ j, A.M j = A.M i) :
    Dense (orbit A i : Set E) := by
  refine A.cyclic.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,rfl⟩
  induction w with
  | nil =>
    rw [Model.run,← mode_zero A i]
    exact in_orbit A i 0
  | cons p w ih =>
    obtain ⟨t,j⟩ := p
    rw [Model.run,a j]
    exact u.move t (act A i ih)

end Haar

end Step

#print axioms Step.Haar.orthonormal
#print axioms Step.Haar.diagonal
#print axioms Step.Haar.act
#print axioms Step.Haar.move
#print axioms Step.Haar.total

end YMCS.Torus.WilsonLoop.Time
