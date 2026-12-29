import StripCutWordTest
/-! Time dependence and a strict gap for the whole selected matrix reduce to two independent tests on diagonal lattice word correlations. -/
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

def Signal (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ)
    (σ : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) :=
  ∃ j, ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ n in atTop, δ ≤ reading g k U h j 0 (φ a) (σ (φ a) n)

theorem Iter.signal (w : Iter g k U h μ σ φ Z E) (l : Tendsto L atTop atTop) :
    Dynamic E ↔ Signal g k U h σ φ := by
  have a := (l.comp w.volume.tendsto_atTop).eventually (eventually_gt_atTop (2+2*h))
  have x (i : ℕ) (v : 2+2*h < L (φ i)) : (((0+1:ℕ):ℝ)+1) < L (φ i)-2*h := by
    push_cast
    linarith
  constructor
  · intro d
    obtain ⟨j,u⟩ := w.spectral.detect one_pos d
    have p : 0 < step E j 0 := by norm_num [Mixed.step,sub_pos] at u ⊢; exact u
    refine ⟨j,_,half_pos p,?_⟩
    filter_upwards [a,(w.unit_outer j 0).eventually (lt_mem_nhds (half_lt_self p))] with i v y
    exact ((w.unit_inner j 0 (φ i) (x i v)).eventually (lt_mem_nhds y)).mono fun _ b => b.le
  rintro ⟨j,δ,p,q⟩
  have v : δ ≤ step E j 0 := by
    refine ge_of_tendsto (w.unit_outer j 0) ?_
    filter_upwards [a,q] with i b y
    exact ge_of_tendsto (w.unit_inner j 0 (φ i) (x i b)) y
  refine ⟨1,1+1,one_pos,by norm_num,fun r => ?_⟩
  have t : step E j 0 = 0 := by simp [Mixed.step,r]
  exact p.not_ge (v.trans_eq t)

theorem Iter.both {m : ℝ} (w : Iter g k U h μ σ φ Z E)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Dynamic E ∧ Spectral E (2*m) ↔ Signal g k U h σ φ ∧ Triples g k U h σ φ m :=
  and_congr (w.signal l) (w.three_iff l p)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
