import JointSmall

/-!
# Quantitative physical separation on the torus
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

variable {δ r u v t ρ : ℝ}


def circular (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

lemma circular_nn (x : ℝ) : 0 ≤ circular x :=
  le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma circular_pos {x : ℝ} (h : ∀ z : ℤ, x ≠ z) : 0 < circular x := by
  apply lt_min _ (sub_pos.mpr (Int.fract_lt_one _))
  exact lt_of_le_of_ne (Int.fract_nonneg _) fun e => h ⌊x⌋ (sub_eq_zero.mp e.symm)

lemma circular_cost {x : ℝ} (p : 0 < t) :
    δ < circular x * t ↔ ∀ z : ℤ, δ < |(x-z)*t| := by
  constructor
  · intro h z
    rw [abs_mul,abs_of_pos p]
    apply h.trans_le
    refine mul_le_mul_of_nonneg_right ?_ p.le
    by_cases b : z ≤ ⌊x⌋
    · refine (min_le_left _ _).trans ((le_trans ?_ (le_abs_self _)))
      exact sub_le_sub_left (by exact_mod_cast b) _
    have e : (⌊x⌋:ℝ)+1 ≤ z := by exact_mod_cast (by omega : ⌊x⌋+1 ≤ z)
    refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
    unfold Int.fract;linarith
  intro h
  have g := h ⌊x⌋
  have e := h (⌊x⌋+1)
  rw [abs_mul,abs_of_pos p,abs_of_nonneg (show 0 ≤ x-(⌊x⌋:ℝ) from Int.fract_nonneg _)] at g
  rw [abs_mul,abs_of_pos p,Int.cast_add,Int.cast_one,abs_of_neg
    (by linarith [Int.lt_floor_add_one x] : x-((⌊x⌋:ℝ)+1)<0)] at e
  unfold circular
  rcases min_choice (Int.fract x) (1-Int.fract x) with d|d
  · rw [d]; exact g
  rw [d,show 1-Int.fract x = -(x-((⌊x⌋:ℝ)+1)) by unfold Int.fract;ring]
  exact e

def ClearAt (X : Samples n) (δ : ℝ) :=
  ∀ i j, i ≠ j → ∃ d, δ < circular (X.2 i d - X.2 j d) * X.1 d

lemma clear_eventually (h : X ∈ separated n) : ∀ᶠ δ in 𝓝 (0:ℝ), ClearAt X δ := by
  unfold ClearAt
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ t => (t e).elim
  obtain ⟨d,g⟩ := h.2 _ _ e
  filter_upwards [gt_mem_nhds (mul_pos (circular_pos g) (h.1 d))] with δ r _
  exact ⟨d,r⟩

lemma ClearAt.periods (h : ClearAt X δ) :
    ∀ᶠ L in 𝓝 X.1, ClearAt (L,X.2) δ := by
  unfold ClearAt
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ t => (t e).elim
  obtain ⟨d,g⟩ := h i j e
  have q : ContinuousAt (fun L : Period => L d) X.1 := (continuous_apply d).continuousAt
  filter_upwards [(q.tendsto.const_mul _).eventually (lt_mem_nhds g)] with L r _
  exact ⟨d,r⟩

lemma ClearAt.rotate (h : ClearAt X δ) : ClearAt (rotateData X) δ := by
  intro i j e
  obtain ⟨d,g⟩ := h i j e
  obtain ⟨a,rfl⟩ := cyc.surjective d
  exact ⟨a,g⟩

lemma ClearAt.translate (h : ClearAt X δ) (D : Axis → ℝ) :
    ClearAt (translateData X D) δ := by
  intro i j e
  obtain ⟨d,g⟩ := h i j e
  exact ⟨d,by simpa only [translateData,add_sub_add_right_eq_sub] using g⟩

lemma ClearAt.shorten (h : X ∈ separated n) (c : ClearAt X δ)
    (p : 0 < t) (g : ∀ i, stamp X i + δ < t) :
    ClearAt (retime X t) δ := by
  intro i j e
  obtain ⟨d,v⟩ := c i j e
  refine ⟨d,?_⟩
  by_cases a : d = 2
  · subst d
    apply (circular_cost (t:=t) p).mpr
    intro z
    let m := ⌊X.2 i 2⌋ - ⌊X.2 j 2⌋ - z
    have y : ((retime X t).2 i 2 - (retime X t).2 j 2 - z)*t =
        stamp X i - stamp X j + m*t := by
      simp only [retime,if_true,m,Int.cast_sub]
      field_simp;ring
    rw [y]
    rcases lt_trichotomy m 0 with f|f|f
    · have d : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith only [mul_le_mul_of_nonneg_right d p.le,stamp_nn h.1 j,g i]
    · rw [f,Int.cast_zero,zero_mul,add_zero]
      have l := (circular_cost (h.1 2)).mp v (⌊X.2 i 2⌋ - ⌊X.2 j 2⌋)
      rw [Int.cast_sub] at l
      unfold stamp phaseOf Int.fract
      convert l using 2
      ring
    have d : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_right d p.le,stamp_nn h.1 i,g j]
  simpa only [retime,if_neg a] using v

#print axioms circular_nn
#print axioms circular_pos
#print axioms circular_cost
#print axioms clear_eventually
#print axioms ClearAt.periods
#print axioms ClearAt.rotate
#print axioms ClearAt.translate
#print axioms ClearAt.shorten

end YMCS.Marked.XJ.Match.Compatible
