import RateInvariant

/-!
# Recover the normalized power sums without the infinite-volume pressure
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

variable {u v z₁ : α → ℝ} {B C : ℝ → Fin m → ℝ}

open Asymptotics

variable {f₁ : Mesh 1 → ℝ} {p₁ : Fin n} {R₁ : Fin n → StateWord}

open Five.Exterior.Counts (excessAt)
open Five.Exterior.Counts.Crossover (ListBound)

def rawLog (l : ℕ) (w : Mesh 1) :=
  Stress.leafLog (beta 1 w.a) l (number w 2) (number w 0) (number w 1)

def replica (l : ℕ) (w : Mesh 1) (p : 0 < k) :=
  Real.exp (rawLog l (longer w p) - k * rawLog l w)

lemma replica_ratio (l : ℕ) (w : Mesh 1) (p : 0 < k) :
    replica l w p = bulkWeight l (longer w p) / bulkWeight l w ^ k := by
  rw [replica,bulkWeight,bulkWeight,← Real.exp_nat_mul,← Real.exp_sub]
  congr 1
  simp only [rawLog,excessAt,Five.Exterior.Counts.Crossover.longer_side,if_true,
    if_neg (by decide : (0:Axis) ≠ 2),if_neg (by decide : (1:Axis) ≠ 2),
    Nat.cast_mul,show (longer w p).a = w.a from rfl]
  ring

def normalized (A : Fin d → ℝ≥0) := fun j => (A j:ℝ) / curve A 1

lemma curve_one (A : Fin d → ℝ≥0) : curve A 1 = ∑ j, (A j:ℝ) := by
  simp only [curve,Real.rpow_one]

lemma unit_le (A : Fin d → ℝ≥0) (j : Fin d) :
    (A j:ℝ) ≤ curve A 1 := by
  rw [curve_one]
  exact single_le_sum (f:=fun i => (A i:ℝ)) (fun i _ => (A i).prop) (mem_univ j)

lemma curve_pos (a : ListBound A₀) (p : 0 < d) : 0 < curve A₀ 1 := by
  have b := unit_le A₀ ⟨0,p⟩
  rw [a.2 _ rfl,NNReal.coe_one] at b
  exact zero_lt_one.trans_le b

lemma normalized_sorted (g : Family V G l L d σ A₀) (p : 0 < d) :
    Sorted (normalized A₀) := by
  have u := curve_pos g.list p
  exact ⟨fun i j b => div_le_div_of_nonneg_right ((family_sorted g).down b) u.le,
    fun i => ⟨div_nonneg (A₀ i).prop u.le,(div_le_one u).mpr (unit_le _ _)⟩⟩

lemma normalized_moment (A : Fin d → ℝ≥0) (j : Fin d) :
    moments (normalized A) j = curve A (↑(j.val+1:ℕ)) / curve A 1 ^ (j.val+1) := by
  simp only [moments,normalized,div_pow,← sum_div,curve,Real.rpow_natCast]

#print axioms replica_ratio
#print axioms curve_one
#print axioms unit_le
#print axioms curve_pos
#print axioms normalized_sorted
#print axioms normalized_moment

end YMCS.Marked.Corner.Clover.Rate
