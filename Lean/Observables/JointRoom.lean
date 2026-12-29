import JointClover

/-!
# Small physical boxes are interior to the observation window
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

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}


lemma count_formula (M : Shape) :
    Forest.count M = ((M 0).val:ℝ)*(M 1).val*(M 2).val := by
  simp [Forest.count,Torus.Site,Fintype.card_pi,Axis,Fin.prod_univ_three,ZMod.card,mul_assoc]

lemma count_short (b : ℝ) (r : ∀ i, ((M i).val:ℝ) < b) (j : Axis) :
    Forest.count M < (M j).val*b^2 := by
  rw [count_formula]
  have h : 0 < b := lt_trans (Nat.cast_pos.mpr (M 0).pos) (r 0)
  have t (i l : Axis) : ((M i).val:ℝ) * (M l).val < b^2 := by
    rw [sq]
    exact (mul_lt_mul_of_pos_left (r l) (Nat.cast_pos.mpr (M i).pos)).trans
      (mul_lt_mul_of_pos_right (r i) h)
  fin_cases j
  · exact (mul_assoc _ _ _).trans_lt (mul_lt_mul_of_pos_left (t 1 2) (by positivity))
  · rw [mul_comm ((M 0).val:ℝ),mul_assoc]
    exact mul_lt_mul_of_pos_left (t 0 2) (by positivity)
  rw [mul_comm _ ((M 2).val:ℝ)]
  exact mul_lt_mul_of_pos_left (t 0 1) (by positivity)

lemma interior_window (p : 0 < F) (a₀ : 0 < a)
    (s : ∀ i, a*F < (M i).val)
    (r : Forest.count M < V*windowFraction a*F^3) : Inside V M F := by
  refine ⟨a,a₀,?_⟩
  have t : Tendsto (fun x : ℝ => x) (𝓝 F) (𝓝 F) := tendsto_id
  have y : ∀ᶠ x in 𝓝 F, ∀ i, a*x < (M i).val := by
    rw [eventually_all]
    exact fun i => (t.const_mul a).eventually (gt_mem_nhds (s i))
  filter_upwards [lt_mem_nhds p,y,((t.pow 3).const_mul (V*windowFraction a)).eventually
    (lt_mem_nhds r)] with x b c d
  exact ⟨b,fun i => (c i).le,d.le⟩

lemma room (v : 0 < V) (p : 0 < F) (y : ∀ i, periods M F i < min 1 V) :
    Inside V M F := by
  let b := min 1 V
  have b₀ : 0 < b := lt_min one_pos v
  have b₁ : b ≤ 1 := min_le_left _ _
  have b₂ : b ≤ V := min_le_right _ _
  have u (i : Axis) : ((M i).val:ℝ) < b*F/4 := by
    have x := y i
    rw [periods,div_mul_eq_mul_div,div_lt_iff₀ p] at x
    change 4 * _ < b * F at x
    linarith
  obtain ⟨j,_,g⟩ := exists_min_image univ (fun i => ((M i).val:ℝ)) univ_nonempty
  let a := ((M j).val:ℝ)/(2*F)
  have c : 0 < a := by unfold a; positivity
  have d : a < 1 := by
    unfold a
    apply (div_lt_one (by positivity)).mpr
    linarith only [u j,mul_le_mul_of_nonneg_right b₁ p.le,p]
  refine interior_window p c (fun i => ?_) ?_
  · apply lt_of_lt_of_le _ (g i (mem_univ i))
    have z : ((M j).val:ℝ)/(2*F)*F = ((M j).val:ℝ)/2 := by field_simp
    exact z.trans_lt (half_lt_self (by positivity))
  rw [windowFraction,min_eq_right d.le]
  refine (count_short _ u j).trans_le ?_
  have z : b^2 ≤ V := (pow_le_of_le_one b₀.le b₁ (by decide : 2 ≠ 0)).trans b₂
  unfold a
  field_simp
  linarith only [z,v]

#print axioms count_formula
#print axioms count_short
#print axioms interior_window
#print axioms room

end YMCS.Marked.XJ.Match.Compatible
