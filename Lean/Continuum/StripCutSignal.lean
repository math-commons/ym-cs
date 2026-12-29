import StripCutPlane
/-! A non-vacuum criterion directly on exact signed, normalized slice measurements. Both separations remain positive. -/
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
open MeasureTheory
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ} {S : Spectrum (box G R)}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ} {Z : ℕ → ℕ → ℝ → ℝ}
    {ρ : ℕ → FiniteMeasure ℝ}

def differenceAt (g : ℝ) (k : ℤ) (U : FamilyTests α R L)
    (j : ℕ) (b : ℝ) (i n : ℕ) :=
  (sampledPair g k (U j i) (L i) b n).re - (sampledPair g k (U j i) (L i) (2*b) n).re

def persistsAt (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (j : ℕ) (b δ : ℝ) :=
  ∀ᶠ i in atTop, ∀ᶠ n in atTop, δ ≤ differenceAt g k U j b (φ i) (σ (φ i) n)

def transform (ρ : FiniteMeasure ℝ) (b : ℝ) := ∫ x, exp (-b*x) ∂(ρ : Measure ℝ)

lemma Iterated.inner_delta (d : Iterated g k U μ σ φ Z ρ) (j i : ℕ)
    (p : 0 < b) (h : 2*b < L i) :
    Tendsto (fun n => differenceAt g k U j b i (σ i n)) atTop
      (𝓝 (Z j i b - Z j i (2*b))) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (d.inner j i b p (by linarith))).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (d.inner j i _ (by positivity) h))

lemma Iterated.outer_delta (d : Iterated g k U μ σ φ Z ρ) (j : ℕ) (p : 0 < b) :
    Tendsto (fun i => Z j (φ i) b - Z j (φ i) (2*b)) atTop
      (𝓝 (transform (ρ j) b - transform (ρ j) (2*b))) :=
  (d.outer j b p).sub (d.outer j (2*b) (by positivity))

theorem Iterated.signal (d : Iterated g k U μ σ φ Z ρ) (l : Tendsto L atTop atTop)
    (p : 0 < b) (v : persistsAt g k U σ φ j b δ) :
    4*δ ≤ (ρ j : Measure ℝ).real (Set.Ioi 0) := by
  have r : Laplace (ρ j : Measure ℝ) (transform (ρ j)) := ⟨d.support j,fun _ _ => rfl⟩
  have f : δ ≤ transform (ρ j) b - transform (ρ j) (2*b) := by
    refine ge_of_tendsto (d.outer_delta j p) ?_
    filter_upwards [v,(l.comp d.volume.tendsto_atTop).eventually (eventually_gt_atTop (2*b))]
      with i h a
    exact ge_of_tendsto (d.inner_delta j (φ i) p a) h
  exact (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)).trans (r.two_times p.le)

theorem Iterated.nonzero_iff (d : Iterated g k U μ σ φ Z ρ) (l : Tendsto L atTop atTop)
    (j : ℕ) (p : 0 < b) :
    0 < (ρ j : Measure ℝ) (Set.Ioi 0) ↔ ∃ δ > 0, persistsAt g k U σ φ j b δ := by
  constructor
  · intro m
    have r : Laplace (ρ j : Measure ℝ) (transform (ρ j)) := ⟨d.support j,fun _ _ => rfl⟩
    have e := sub_pos.mpr (r.strict p m)
    refine ⟨_,half_pos e,?_⟩
    filter_upwards [(d.outer_delta j p).eventually (lt_mem_nhds (half_lt_self e)),
      (l.comp d.volume.tendsto_atTop).eventually (eventually_gt_atTop (2*b))] with i h a
    exact ((d.inner_delta j (φ i) p a).eventually (lt_mem_nhds h)).mono fun _ t => t.le
  rintro ⟨δ,a,q⟩
  have v := lt_of_lt_of_le (by positivity : 0 < 4*δ) (d.signal l p q)
  exact pos_iff_ne_zero.mpr (fun z => v.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z))

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
