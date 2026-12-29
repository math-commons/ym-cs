import RatePlane

/-!
# All the rates in increasing order, with repetitions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}
variable (P : Parameters d D)

open Periodic (expandAt tiled firstVolume)
open Discrete (number from_bind bind_limit)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Five.Exterior.Counts (Thermodynamic)
variable {μ : ℝ} {w : Mesh 1}

open Five.Exterior.Counts.Crossover (level count longer_volume)
variable {U₀ : Fin d → ℝ}

def ordered (a : Fin m → ℝ) := a ∘ Tuple.sort a

lemma ordered_mono (a : Fin m → ℝ) : Monotone (ordered a) := Tuple.monotone_sort a

lemma ordered_sum (a : Fin m → ℝ) (f : ℝ → ℝ) : ∑ j, f (ordered a j) = ∑ j, f (a j) :=
  Equiv.sum_comp (Tuple.sort a) (f ∘ a)

def damp (a : Fin m → ℝ) (X : ℝ) := fun j => Real.exp (-(a j * X))

lemma damp_sorted (v : Monotone a) (e : ∀ i, 0 ≤ a i) (u : 0 ≤ x) : Sorted (damp a x) :=
  ⟨fun _ _ p => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (v p) u)),
    fun i => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (e i) u))⟩⟩

lemma damp_nat (a : Fin m → ℝ) (X : ℝ) (i : Fin m) (s : ℕ) :
    damp a X i ^ s = damp a (s*X) i := by
  rw [damp,damp,← Real.exp_nat_mul]
  congr 1
  ring

def Parameters.labels : Fin d ≃ (Σ i, Fin (P.copies i)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,P.total])).symm

def Parameters.raw (a : ℝ) (i : Fin d) :=
  P.rate (P.labels i).1 (P.labels i).2 a

def Parameters.flat (a : ℝ) := ordered (P.raw a)

lemma Parameters.nn (a : ℝ) (i : Fin d) : 0 ≤ P.flat a i := coefficient_nn _ _ _

theorem Parameters.flat_sum (a X : ℝ) : ∑ j, damp (P.flat a) X j = P.price a X := by
  unfold damp flat
  rw [ordered_sum (P.raw a) (fun x => Real.exp (-(x * X)))]
  refine (P.labels.sum_comp (fun j => Real.exp (-(P.rate j.1 j.2 a * X)))).trans ?_
  rw [Fintype.sum_sigma]
  rfl

#print axioms ordered_mono
#print axioms ordered_sum
#print axioms damp_sorted
#print axioms damp_nat
#print axioms Parameters.nn
#print axioms Parameters.flat_sum

end YMCS.Marked.Corner.Clover.Rate
