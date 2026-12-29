import WilsonSpacePacketBessel
/-!
# Integrated excess over the midpoint detects dynamics
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)

open Time.Beam
variable {μ : FiniteMeasure Band}


def excess (G : ℝ → ℝ) := ∫ t, G t - G (1/2) ∂clock

lemma midpoint_lower {G : ℝ → ℝ} (a : Spectral G μ) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    G (1/2) ≤ G t ∧ (G (1/2) < G t → Active μ) := by
  by_cases m : t = 1/2
  · simp [m]
  have x : (0:ℝ) ∈ interval := by norm_num [interval]
  have y : t-1/2 ∈ interval := ⟨by linarith [e.1],by linarith [e.2]⟩
  have z : |(0:ℝ)| < |t-1/2| := by rw [abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr m)
  have h := And.intro (signal a x y z).1 (strict_signal a x y z).mp
  rwa [add_zero,show 1/2 + (t-1/2) = t by ring] at h

theorem excess_iff {G : ℝ → ℝ} (a : Spectral G μ)
    (c : ContinuousOn G (Set.Ioo (0:ℝ) 1)) (d : Integrable G clock) :
    0 < excess G ↔ Active μ := by
  have h : 0 ≤ᵐ[clock] fun t => G t - G (1/2) :=
    clock_ae.mono fun _ e => sub_nonneg.mpr (midpoint_lower a e).1
  constructor
  · intro p
    by_contra k
    have w : excess G = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae h (d.sub (integrable_const _))).mpr ?_
      filter_upwards [clock_ae] with t e
      obtain ⟨s,r⟩ := midpoint_lower a e
      exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt (mt r k)) s)
    exact p.ne' w
  intro p
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) ?_
  intro e
  have z := (integral_eq_zero_iff_of_nonneg_ae h (d.sub (integrable_const _))).mp e.symm
  have b : G (3/4) - G (1/2) = 0 :=
    Measure.eqOn_Ioo_of_ae_eq (μ:=volume) z (c.sub continuousOn_const)
      continuousOn_const (by norm_num : (3/4:ℝ) ∈ Set.Ioo (0:ℝ) 1)
  have y := (strict_signal a (s:=0) (t:=1/4) (by norm_num [interval])
    (by norm_num [interval]) (by norm_num)).mpr p
  rw [add_zero,show (1/2:ℝ) + 1/4 = 3/4 by norm_num] at y
  exact (sub_pos.mpr y).ne' b

#print axioms midpoint_lower
#print axioms excess_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
