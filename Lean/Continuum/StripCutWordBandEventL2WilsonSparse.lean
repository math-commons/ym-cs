import StripCutWordBandEventL2WilsonFailure
import StripCutWordBandEventL2WilsonCofinal
/-! Cofinal delays, volumes and meshes suffice in the exceptional fraction test. Arbitrarily small losses in the exponential base are allowed. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def SparseTail (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i q, exp (-m) < q → ∃ᶠ r : ℕ in atTop, ∃ᶠ a in atTop, ∃ᶠ t in atTop,
    fraction (pathSlope g k α R L P Q Z ψ φ i r a t) (q^(2*r)) ≤ q^(2*r)

lemma eventually_smaller {q l b : ℝ} (p : 0 < q) (a : q < l) (u : 0 < b) :
    ∀ᶠ r : ℕ in atTop, q^(2*r) < b*l^(2*r) := by
  have e := p.trans a
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p.le e.le)
    ((div_lt_one e).mpr a)
  have d := z.comp (show Tendsto (fun r : ℕ => 2*r) atTop atTop from
    tendsto_atTop_mono (f := id) (fun i => show i ≤ 2*i by omega) tendsto_id)
  filter_upwards [d.eventually (gt_mem_nhds u)] with r f
  simp only [Function.comp_apply,div_pow] at f
  exact (div_lt_iff₀ (pow_pos e _)).mp f

lemma fraction_decreasing {J : Type} [Fintype J] (f : J → ℝ) (h : x ≤ y) :
    fraction f y ≤ fraction f x := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i u
  exact mem_filter.mpr ⟨mem_univ _,h.trans_lt (mem_filter.mp u).2⟩

theorem sparse_not_slow (h : SparseTail g k α R L P Q Z ψ φ m₀) :
    ¬ Slow g k α R L P Q Z ψ φ m₀ := by
  rintro ⟨i,l,b,y,p,d⟩
  obtain ⟨q,a,z⟩ := exists_between y
  obtain ⟨r,f,e⟩ := ((h i q a).and_eventually (eventually_smaller ((exp_pos _).trans a) z p)).exists
  obtain ⟨n,j,t⟩ := (f.and_eventually (d r)).exists
  obtain ⟨m,u,v⟩ := (j.and_eventually t).exists
  exact e.not_ge (v.trans ((fraction_decreasing _ e.le).trans u))

theorem caps_sparse (h : PathCaps g k α R L P Q Z ψ φ m₀) :
    SparseTail g k α R L P Q Z ψ φ m₀ := by
  intro i q a
  refine (Eventually.of_forall fun r => ?_).frequently
  have p := pow_pos (exp_pos (-m₀)) (2*r)
  refine ((h i r _ p).mono fun u e => ?_).frequently
  refine (e.mono fun t b => ?_).frequently
  have z := pow_le_pow_left₀ (exp_pos (-m₀)).le a.le (2*r)
  have v : ∀ s, pathSlope g k α R L P Q Z ψ φ i r u t s ≤ q^(2*r) :=
    fun s => (b s).trans (by linarith only [z])
  rw [fraction_zero v]
  exact (p.trans_le z).le

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
