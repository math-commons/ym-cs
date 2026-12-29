import WilsonSpaceSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# A nonconstant thermal profile forces both signs of the self-adjoint generator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open scoped Interval
variable {x y a b : E}

variable {s t : ℝ} {p : ℕ}


theorem generator_slope (p : ℕ) (a : s ∈ interval) (b : t ∈ interval) (d : s < t) :
    ∃ v : (generator u).domain,
      (⟪(v:E),generator u v⟫_ℂ).re = (lag W p t - lag W p s)/(t-s) := by
  have e : Set.Icc s t ⊆ interval := Set.Icc_subset_Ioo a.1 b.2
  obtain ⟨r,m,h⟩ := exists_hasDerivAt_eq_slope (lag W p) (rate φ p) d
    (fun _ w => (slope u p (e w)).continuousAt.continuousWithinAt)
    (fun _ w => slope u p (e (Set.Ioo_subset_Icc_self w)))
  have z := half_lag (e (Set.Ioo_subset_Icc_self m))
  have y := (generator_iff u _ _).mpr (state_generator u p z)
  obtain ⟨w,hx,hy⟩ := (LinearPMap.mem_graph_iff _).mp y
  refine ⟨w,?_⟩
  rw [hx,hy]
  exact h

def TwoSigns (A : E →ₗ.[ℂ] E) : Prop :=
  (∃ v : A.domain, (⟪(v:E),A v⟫_ℂ).re < 0) ∧
  (∃ v : A.domain, 0 < (⟪(v:E),A v⟫_ℂ).re)

theorem two_signs {μ : FiniteMeasure Time.Beam.Band}
    (d : Spectral (fun t => (W p p t).re) μ) (r : Active μ) :
    TwoSigns (generator u) := by
  have a : (0:ℝ) ∈ interval := by norm_num [interval]
  have b : (1/4:ℝ) ∈ interval := by norm_num [interval]
  have f : (-(1/4):ℝ) ∈ interval := by norm_num [interval]
  have h₁ : lag W p 0 < lag W p (1/4) :=
    sub_lt_sub_right ((strict_signal d a b (by norm_num)).mpr r) _
  have h₂ : lag W p 0 < lag W p (-(1/4)) :=
    sub_lt_sub_right ((strict_signal d a f (by norm_num)).mpr r) _
  obtain ⟨v,h⟩ := generator_slope u p f a (by norm_num)
  obtain ⟨w,k⟩ := generator_slope u p a b (by norm_num)
  exact ⟨⟨v,h.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr h₂) (by norm_num))⟩,
    ⟨w,lt_of_lt_of_eq (div_pos (sub_pos.mpr h₁) (by norm_num)) k.symm⟩⟩

#print axioms generator_slope
#print axioms TwoSigns
#print axioms two_signs
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
