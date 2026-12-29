import StripCutWordJoint
/-! The three-time test applies to the exact signed lattice words and excludes a positive energy interval in every finite complex direction. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

def reading (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ) (i n a r : ℕ) :=
  (sampled g k U h a ((n:ℝ)+1) r i i).re -
  (sampled g k U h a (((n+1:ℕ):ℝ)+1) r i i).re

lemma Iter.unit_inner (w : Iter g k U h μ σ φ Z E) (i n a : ℕ)
    (p : ((n+1:ℕ):ℝ)+1 < L a-2*h) :
    Tendsto (fun r => reading g k U h i n a (σ a r)) atTop (𝓝 (step (Z a) i n)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp
    (w.inner a ((n:ℝ)+1) (by positivity) (by push_cast at p; linarith) i i)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (w.inner a _ (by positivity) p i i))

lemma Iter.unit_outer (w : Iter g k U h μ σ φ Z E) (i n : ℕ) :
    Tendsto (fun a => step (Z (φ a)) i n) atTop (𝓝 (step E i n)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp
    (w.outer ((n:ℝ)+1) (by positivity) i i)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp
      (w.outer (((n+1:ℕ):ℝ)+1) (by positivity) i i))

def Triples (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i N : ℕ, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a in atTop, ∀ᶠ r in atTop,
      reading g k U h i (n+1) (φ a) (σ (φ a) r) -
        exp (-m)*reading g k U h i n (φ a) (σ (φ a) r) < ε

theorem Iter.three_iff {m : ℝ} (w : Iter g k U h μ σ φ Z E)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Spectral E (2*m) ↔ Triples g k U h σ φ m := by
  rw [w.spectral.sparse_iff p]
  have v (n : ℕ) := (l.comp w.volume.tendsto_atTop).eventually
    (eventually_gt_atTop ((((n+1:ℕ):ℝ)+1)+2*h))
  have u (i n : ℕ) := (w.unit_outer i (n+1)).sub ((w.unit_outer i n).const_mul (exp (-m)))
  constructor
  · intro q i N
    obtain ⟨n,h,b⟩ := q i N
    refine ⟨n,h,fun ε e => ?_⟩
    filter_upwards [v (n+1),v n,(u i n).eventually (gt_mem_nhds
      ((sub_nonpos.mpr b).trans_lt e))] with a y z d
    exact ((w.unit_inner i (n+1) (φ a) (lt_sub_iff_add_lt.mpr y)).sub
      ((w.unit_inner i n (φ a) (lt_sub_iff_add_lt.mpr z)).const_mul (exp (-m)))).eventually (gt_mem_nhds d)
  intro q i N
  obtain ⟨n,h,b⟩ := q i N
  refine ⟨n,h,?_⟩
  by_contra! a
  obtain ⟨ε,r,s⟩ := exists_between (sub_pos.mpr a)
  refine s.not_ge (le_of_tendsto (u i n) ?_)
  filter_upwards [v (n+1),v n,b ε r] with t y z d
  exact le_of_tendsto ((w.unit_inner i (n+1) (φ t) (lt_sub_iff_add_lt.mpr y)).sub
    ((w.unit_inner i n (φ t) (lt_sub_iff_add_lt.mpr z)).const_mul (exp (-m)))) (d.mono fun _ j => j.le)


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
