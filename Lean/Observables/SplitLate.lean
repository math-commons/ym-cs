import SplitReadings
import SplitStrict
import SplitClose

/-!
# The square and rectangle counts on every sufficiently large grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

lemma strict_sides (f : Replicas.Profile l Z₀) (p : 0 < n)
    (v : -ε < Band.cost (Stress.rect Z₀) d (2*unitSize n) (unitSize n) (2*unitSize n))
    (z : -ε < Band.cost (Stress.rect Z₀) d (2*unitSize n) (2*(2*unitSize n)) (unitSize n)) :
    LimitsAt l d n ε := by
  haveI := BoxControl.fine_live
  have i : 0 < 2*n := by omega
  have j : 0 < 2*(2*n) := by omega
  have q := count_limit f d i p i
  have y := count_limit f d i j p
  rw [size_double] at q
  rw [size_double (2*n),size_double] at y
  exact ((q.eventually (lt_mem_nhds v)).and (y.eventually (lt_mem_nhds z))).frequently.mono
    fun _ g => ⟨g.1.le,g.2.le⟩

lemma square_threshold (d n : ℕ) (μ : ℝ) :
    6*(pref d * exp (-μ*unitSize n)) < threshold d (μ/2) n ^ 2/64 := by
  have p := pref_pos d
  rw [threshold,mul_pow,sq (exp _),← exp_add,
    show -(μ/2)*unitSize n+ -(μ/2)*unitSize n = -μ*unitSize n by ring]
  have v := mul_le_mul_of_nonneg_right (pref_ge d)
    (show 0 ≤ pref d * exp (-μ*unitSize n) by positivity)
  linarith only [v,show 0 < pref d * exp (-μ*unitSize n) by positivity]

theorem late_count (p : 0 < d) (u : 0 < μ) (h : Fast (Stress.rect Z₀) z d (pref d) μ) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (unitSize n) (2*unitSize n),
      ∀ x ∈ Set.Icc (unitSize n) (4*unitSize n),
      ∀ y ∈ Set.Icc (unitSize n) (4*unitSize n),
        |Band.cost (Stress.rect Z₀) d t x y| < threshold d (μ/2) n ^ 2/64 := by
  have v : Tendsto unitSize atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)
  have g : (0:ℝ) < d := by exact_mod_cast p
  filter_upwards [v.eventually (h 4),eventually_gt_atTop 0,
    (threshold_limit d u).eventually (gt_mem_nhds g)] with n w k a
  intro t i x j y r
  have q : 0 < unitSize n := by unfold unitSize; positivity
  have b : t ∈ Set.Icc (unitSize n) (4*unitSize n) :=
    ⟨i.1,by linarith only [i.2,q]⟩
  have e : 2*t ∈ Set.Icc (unitSize n) (4*unitSize n) :=
    ⟨by linarith only [i.1,q],by linarith only [i.2]⟩
  change threshold d μ n < d at a
  unfold threshold at a
  exact lt_of_le_of_lt (close_count p (by linarith only [a,g]) (w t b x j y r)
    (w _ e _ j _ r)) (square_threshold d n μ)

#print axioms strict_sides
#print axioms square_threshold
#print axioms late_count

end YMCS.Marked.InfiniteBox.FiniteRead
