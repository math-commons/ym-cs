import DepthBands
import DepthRight
import SheetBoth
import CellStrict

/-! A single right-continuous observable of the bare inverse coupling.
Two roundings are compared by keeping precisely the same price profile. -/
set_option autoImplicit false
open Real Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements Bridge.Chart ShortTrace
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
open YMCS.Depth
variable {l m : ℕ+} {k : ℤ} {τ R t x y V b σ : ℝ}

def bareBill (k : ℤ) (t x y β : ℝ) :=
  let M := atStop t x y β
  2 * log (Z M β k).re - log (Z (twiceTime M) β k).re

lemma depth_zero (l : ℕ+) (k : ℤ) (t x y β : ℝ) :
    actualBill l k β (atStop t x y β) 0 = bareBill k t x y β := by
  simp [actualBill,rawLog,inputGrid,bareBill]

lemma stable_stop (q : 0 < t) (j : 0 < x) (c : 0 < y) {β : ℝ} (p : 0 < β) :
    ∀ᶠ z in 𝓝[>] β, atStop t x y z = atStop t x y β := by
  have u := cell_live q j c
  have v := Filter.eventually_all.mpr (fun i => round_stable_right (u i) p)
  filter_upwards [v] with z h
  funext i
  simp only [atStop,meshOf,roundSize,h i]

theorem bare_right (k : ℤ) (q : 0 < t) (j : 0 < x) (c : 0 < y) :
    ∀ β : ℝ, 0 < β → ContinuousWithinAt (bareBill k t x y) (Set.Ioi β) β := by
  intro β p
  have f (M : Shape) : ContinuousAt (fun z => log (Z M z k).re) β :=
    (Complex.continuous_re.comp (continuous_wilson_coupling M k)).continuousAt.log
      (strict_trace M p.le k).2.ne'
  let M := atStop t x y β
  have v := ((continuousAt_const (y := (2 : ℝ))).mul (f M)).sub (f (twiceTime M))
  refine v.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [stable_stop q j c p] with z h
    simp only [bareBill,h,M,Pi.sub_apply,Pi.mul_apply]
  rfl

lemma Profile.bare {a w : ℕ → ℝ} {f : Period → ℝ}
    (v : Profile a w 4 k f) (q : 0 < t) (j : 0 < x) (c : 0 < y)
    {S : ℕ → ℝ} (d : ∀ i, 0 < S i) (u : Tendsto S atTop atTop)
    (e : ∀ i, a i = (S i)⁻¹) :
    Tendsto (fun i => bareBill k t x y (S i)) atTop (𝓝 (defect f t x y)) := by
  have b := v.cover q j c (l := 1) (N := fun _ => 0) (φ := id) d u
    (by simpa only [pow_zero,mul_one,id_eq] using e)
  simpa only [depth_zero] using b

/-- Arbitrary depths and arbitrary positive boxes. This comparison does
not assume a unique limiting profile. -/
theorem reround (l : ℕ+) (s : CanonicalPrices k) (q : 0 < t) (j : 0 < x) (c : 0 < y) :
    UniformRead (fun F n => actualBill l k F (atStop t x y F) n -
      bareBill k t x y (F*l.val^n)) 0 := by
  apply uniform_criterion
  intro S d u N
  let T := fun i => S i*l.val^(N i)
  have p (i) : 0 < T i := by unfold T; have := d i; positivity
  have v : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_mul_of_one_le_right (d i).le (one_le_pow₀ (by exact_mod_cast l.pos))) u
  obtain ⟨φ,g,w,_,z,_⟩ := s 4 (by norm_num) (fun i => (T i)⁻¹)
    (fun i => inv_pos.mpr (p i)) (stop_spacing v)
  have a := z.cover q j c (l := l) (S := S ∘ φ) (N := N ∘ φ) (φ := id) (fun i => d _)
    (u.comp w.tendsto_atTop) (fun i => rfl)
  have b := z.bare q j c (S := T ∘ φ) (fun i => p _) (v.comp w.tendsto_atTop) (fun i => rfl)
  refine ⟨φ,?_⟩
  simpa only [Function.comp_apply,T,sub_self] using a.sub b

theorem PartitionLimit.bare (h : PartitionLimit k) (s : CanonicalPrices k)
    (q : 0 < t) (j : 0 < x) (c : 0 < y) : TailSmall (bareBill k t x y) := by
  have four : (0:ℝ) < 4 := by norm_num
  obtain ⟨f,v⟩ := s.has four
  have b : UniformRead (fun F _ => bareBill k t x y F) (defect f t x y) := by
    apply uniform_criterion
    intro S d u _
    obtain ⟨φ,g,w,o,z,_⟩ := s 4 four (fun i => (S i)⁻¹)
      (fun i => inv_pos.mpr (d i)) (stop_spacing u)
    have i := h.unique four _ _ v ⟨o,_,fun i => inv_pos.mpr (d (φ i)),
      (stop_spacing u).comp w.tendsto_atTop,z⟩
    have a : defect f t x y = defect g t x y := by
      rw [defect,defect,i (cell_live q j c),i (cell_live (by positivity : 0 < 2*t) j c)]
    rw [a]
    exact ⟨φ,z.bare q j c (S := S ∘ φ) (fun i => d _) (u.comp w.tendsto_atTop) (fun i => rfl)⟩
  intro ε e
  obtain ⟨B,u⟩ := eventually_atTop.mp (b _ (half_pos e))
  refine ⟨B,fun F G i j => ?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (u F i 0),abs_le.mp (u G j 0)]

end
end YMCS.Torus.ObservationGrid
