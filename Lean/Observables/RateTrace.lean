import RateSpectrum

/-!
# Summable error for the whole ordered list of transfer eigenvalue powers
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

lemma leading_valid (l : ℕ) (w : Mesh 1) : Five.Exterior.UnitList (leading l w) :=
  Five.Exterior.Counts.valid (Stress.bare_valid l (number w 0) (number w 1)
    (by have := w.pos; unfold beta; positivity : 0 ≤ beta 1 w.a)) (w.counts 2)

lemma extended_sum (a : Fin m → ℝ) : Summable (extend a) := by
  apply (summable_nat_add_iff m).mp
  simpa only [extend,dif_neg (Nat.not_lt.mpr (Nat.le_add_left _ _))] using
    (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

lemma trace_split (l : ℕ) (w : Mesh 1) (a : Fin d → ℝ) :
    ∑' j, |leading l w j - extend a j| =
      (∑ j, |leading l w j.val - a j|) + ∑' j, leading l w (j+d) := by
  have b := leading_valid l w
  have y := (b.sum.sub (extended_sum a)).abs
  rw [← y.sum_add_tsum_nat_add d,Finset.sum_range]
  simp only [extend,dif_pos (Fin.isLt _),Fin.eta,dif_neg
    (Nat.not_lt.mpr (Nat.le_add_left _ _)),sub_zero,abs_of_nonneg (b.nn _)]

lemma tail_limit (g : Scale φ G L) (u : Least l d) :
    Tendsto (fun i => ∑' j, leading l (G i) (j+d)) φ (𝓝 0) := by
  obtain ⟨_,v⟩ := u.domain
  obtain ⟨_,z,b⟩ := g.window v
  exact (Five.Exterior.Counts.Crossover.vanish z v (g.fits b 2) (g.fits b 0) (g.fits b 1)).2

theorem Parameters.trace_error (g : Scale φ G L) :
    Tendsto (fun i => ∑' j, |leading l (G i) j -
      extend (damp (P.flat (G i).a) (size (G i))) j|) φ (𝓝 0) := by
  simp_rw [trace_split]
  have y := (tendsto_finsetSum univ fun j _ => (P.spectrum g j).abs).add (tail_limit g P.least)
  simpa only [abs_zero,sum_const_zero,zero_add] using y

#print axioms leading_valid
#print axioms extended_sum
#print axioms trace_split
#print axioms tail_limit
#print axioms Parameters.trace_error

end YMCS.Marked.Corner.Clover.Rate
