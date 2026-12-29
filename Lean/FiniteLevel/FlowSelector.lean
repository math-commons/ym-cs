import FlowScan
/-!
# An approximately minimal speed selected from rational couplings
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

open ThinDisk

def sample (k : ℤ) (n m j i : ℕ) :=
  |speed k n m j (point (bins n m j) i)|

def eligible (k : ℤ) (n m j i : ℕ) : Prop :=
  i ≤ bins n m j ∧ ∀ z ≤ bins n m j, sample k n m j i ≤ sample k n m j z + 1/((j:ℝ)+1)

theorem exists_eligible (k : ℤ) (n m j : ℕ) :
    ∃ i, eligible k n m j i := by
  obtain ⟨i,w,e⟩ := (range (bins n m j + 1)).exists_min_image (sample k n m j)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨i,Nat.lt_succ_iff.mp (mem_range.mp w),fun z t =>
    (e z (mem_range.mpr (Nat.lt_succ_of_le t))).trans (le_add_of_nonneg_right (by positivity))⟩

def ceiling (r : ℕ) := (testPrice r)⁻¹

lemma ceiling_pos (r : ℕ) : 0 < ceiling r := inv_pos.mpr (testPrice_pos r)

lemma small (o : 0 < r) (w : ThinDisk.index r ≤ n) (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2, pureValue l n m j x ≤ ceiling r := by
  filter_upwards [high o w u m] with j t x h
  rw [pureValue,Real.exp_neg]
  exact (inv_anti₀ (testPrice_pos _) (t _ (rel j h)).le)

lemma mesh_error (l r : ℕ) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      ceiling r + ceiling r * (4 + bound l D) * (1/((j:ℝ)+1)) + 1/((j:ℝ)+1) <
        3/2 * ceiling r := by
  have e : Tendsto (fun j : ℕ => 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have t := (tendsto_const_nhds (x:=ceiling r) |>.add
    (e.const_mul (ceiling r * (4 + bound l D)))).add e
  exact t.eventually_lt_const (by linarith [ceiling_pos r])

theorem selector (o : 0 < r) (w : ThinDisk.index r ≤ n) (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ i, eligible l n m j i → sample l n m j i < 3/2 * ceiling r := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  filter_upwards [sizing n m 1,sizing n m 2,cancellation l n m one_pos,small o w u m,
    mesh_error l r D] with j e v a b d i z
  obtain ⟨q,t,g⟩ := scan e v p a b
  exact (z.2 q t).trans_lt ((add_le_add_left g _).trans_lt d)

#print axioms exists_eligible
#print axioms small
#print axioms selector

end YMCS.Marked.FiniteLevel.Flow
