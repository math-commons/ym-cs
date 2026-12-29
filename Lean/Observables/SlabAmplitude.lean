import ConditionalForm

/-!
# Unnormalized amplitudes for a finite-rank thermal test

The reference probabilities may be chosen independently of the slab.
No estimate divides by its pointwise trace. This permits zeros.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff
open Torus.Bridge.Chart
open YMCS.Marked.XJ.Match.Cross.Gram.Board
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist


variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r n : ℕ} {w a : ℕ → ℝ} {ε t M : ℝ}

def secondMass (p : κ → ℝ) (q c : κ → ι → ℝ) :=
  ∑ z, p z * ∑ i, q z i * c z i ^ 2

def meanMass (p : κ → ℝ) (q c : κ → ι → ℝ) :=
  ∑ z, p z * (∑ i, q z i * c z i)^2

def fineMass (p : κ → ℝ) (q c : κ → ι → ℝ) (bill : κ → ℝ) :=
  ∑ z, p z * ((∑ i, q z i * c z i)^2 + bill z)

structure Amplitudes (w : ℕ → ℝ) (r : ℕ) (p : κ → ℝ)
    (q c d : κ → ι → ℝ) (bill : κ → ℝ) : Prop where
  base : ∀ z, 0 ≤ p z
  fibre : ∀ z i, 0 ≤ q z i
  norm : ∀ z, ∑ i, q z i = 1
  trace : ∑' i, w i = secondMass p q c + secondMass p q d
  trial : ∃ (a : ℕ → ℝ) (n : ℕ), TrialWeights a r ∧ r ≤ n ∧
    secondMass p q d ≤ ∑ i ∈ range n, a i * w i
  variance : ∀ z,
    ∑ i, q z i * (c z i - ∑ j, q z j * c z j)^2 ≤ bill z

variable {p : κ → ℝ} {q c d : κ → ι → ℝ} {bill : κ → ℝ}

lemma mean_variance (p x : ι → ℝ) (h : ∑ i, p i = 1) :
    ∑ i, p i * x i ^ 2 =
      (∑ i, p i * x i)^2 + ∑ i, p i * (x i - ∑ j, p j * x j)^2 := by
  let m := ∑ i, p i*x i
  have l (i) : p i * (x i-m)^2 = p i*x i^2 - p i*x i*(2*m) + p i*m^2 := by ring
  change _ = m^2 + ∑ i, p i * (x i-m)^2
  simp_rw [l]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,h]
  change _ = m^2 + (_ - m * (2*m) + 1*m^2)
  ring

lemma Amplitudes.outside (s : Amplitudes w r p q c d bill) :
    secondMass p q c ≤ fineMass p q c bill := by
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (s.base z)
  rw [mean_variance _ _ (s.norm z)]
  exact add_le_add le_rfl (s.variance z)

lemma Amplitudes.inside (s : Amplitudes w r p q c d bill) :
    meanMass p q d ≤ secondMass p q d := by
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (s.base z)
  rw [mean_variance _ _ (s.norm z)]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (s.fibre z i) (sq_nonneg _))

theorem Amplitudes.loss (s : Amplitudes w r p q c d bill)
    (j : 0 ≤ ε) (l : ε ≤ 1)
    (b : (1-ε)*fineMass p q c bill ≤ ε*meanMass p q d) :
    TrialLoss w r ε := by
  obtain ⟨a,n,v,u,h⟩ := s.trial
  refine ⟨a,n,v,u,le_trans ?_ h⟩
  rw [s.trace]
  have z := (mul_le_mul_of_nonneg_left s.outside (sub_nonneg.mpr l)).trans
    (b.trans (mul_le_mul_of_nonneg_left s.inside j))
  linarith only [z]

/-- A common epsilon can be tested without any divisions, even when
the dimension of the finite quadrature changes along the cutoff. -/
def AmplitudeTest (w : ℕ → ℝ) (r : ℕ) (ε : ℝ) :=
  ∃ m n : ℕ, ∃ (p : Fin m → ℝ) (q c d : Fin m → Fin n → ℝ) (bill : Fin m → ℝ),
    Amplitudes w r p q c d bill ∧ (1-ε)*fineMass p q c bill ≤ ε*meanMass p q d

theorem amplitude_gap {f : ℝ → ℝ} {W : ℕ → ℕ → ℝ} {u X : ℕ → ℝ}
    (z : Strip.Cutoff.Data f W) (h : HeatList f X)
    (y : 0 < t) (e : Tendsto u atTop (𝓝 t))
    (v : ∃ᶠ i in atTop, AmplitudeTest (Strip.Cutoff.power (W i) (u i)) r ε)
    (j : 0 ≤ ε) (k : ε < 1) (l : ε*r ≤ (1-ε)*exp (-M*t)) :
    fraction X r t ≤ ε ∧ Above X r M := by
  refine trial_gap z h y e (v.mono fun i a => ?_) j k l
  obtain ⟨_,_,_,_,_,_,_,s,b⟩ := a
  exact s.loss j k.le b

#print axioms mean_variance
#print axioms Amplitudes.outside
#print axioms Amplitudes.inside
#print axioms Amplitudes.loss
#print axioms amplitude_gap

end YMCS.Five.Exterior.Slab
