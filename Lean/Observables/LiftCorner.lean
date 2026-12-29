import NoiseField

/-!
# The fine and coarse clover positions lie in one periodic cell
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}

open YMCS.Torus.Cells YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries YMCS.AbsoluteComposition
open YMCS.SpatialCost YMCS.RowSubstitution
variable {J Γ Λ : Type} [AddCommMonoid J] {l : ℕ+} {ρ r : ℝ}

open YMCS.Torus.Vacuum.Slice (Scaled scaledSite unit_step)
variable {x : Site M}

variable {n : ℕ} {A : Locations n} {P : Fin n → Label} {F τ : ℝ}
open Torus.Rigid Cyclic Stencil Replicas Refinement SiteRegularity


lemma address_parent (l : ℕ+) (M : Shape) (A : Locations n) (i : Fin n) :
    parent l M (address (Cells.fine l M) A i) = address M A i := by
  funext j
  let q := (Cells.fine l M j).val
  have p : (0:ℝ) < q := Nat.cast_pos.mpr (Cells.fine l M j).pos
  have b : ⌊Int.fract (A i j) * q⌋₊ < q := by
    exact_mod_cast (Nat.floor_le (mul_nonneg (Int.fract_nonneg (A i j)) p.le)).trans_lt
      (mul_lt_of_lt_one_left p (Int.fract_lt_one _))
  rw [parent,address,snap,ZMod.val_natCast_of_lt b]
  change (↑(⌊Int.fract (A i j) * (↑(l.val*(M j).val):ℝ)⌋₊ / l.val) : ZMod (M j).val) = _
  rw [Nat.cast_mul,mul_comm (l.val:ℝ),← mul_assoc,Nat.mul_cast_floor_div_cancel l.pos.ne']
  rfl

lemma address_corner (l : ℕ+) (M : Shape) (A : Locations n) (i : Fin n) :
    dist (scaledSite l (address (Cells.fine l M) A i))
      (scaledSite l (start l (address M A i))) ≤ 3 := by
  rw [dist_comm,← address_parent l M A i,scaledSite,scaledSite,
    Ward.Path.scaled (by positivity),one_div]
  have e := distance_corner l (address (Cells.fine l M) A i)
  rw [Ward.Path.corner,Ward.Path.scaled (ratio_pos _).le] at e
  exact e

def onLinks (φ : Placement Γ M) (ρ : ℝ) (f : Field M → ℂ) (u : Γ → ℝ) :=
  f (linksOf (angles φ ρ u))

lemma local_fine (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label) (i : Fin n)
    (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M)
    (k : ∀ e j, q (φ e j) = scaledSite l e.1) (h : 0 ≤ ρ) (t : l.val*ρ ≤ 1/6656) :
    ∃ X : Series Γ, ‖X‖ ≤ 128*2^8 ∧
      Local X q (scaledSite l (start l (address M A i))) 16
        (onLinks φ ρ (fieldAt (Cells.fine l M) A P i)) := by
  have p : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  have a : ρ ≤ 1/6656 := (le_mul_of_one_le_left h p).trans t
  have bound : ∀ e j k, ‖positive φ ρ e j k‖ ≤ 2 := fun e =>
    near_link (exp_near _ (gen_bound (φ e) h) (by linarith only [a])) (by linarith only [a])
  let x := address (Cells.fine l M) A i
  have word := clover_word x (P i) (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨X,b,v⟩ := word.series (by norm_num) (positive φ ρ) (fun e _ => bound e)
  refine ⟨X,b,fun u hu => v _ _ (fun e _ => positive_read φ ρ u hu e),fun u w d => ?_⟩
  apply word.locality
  intro e he
  apply MeanSeries.agree
  intro j
  apply d
  rw [k]
  have y : dist (scaledSite l e.1) (scaledSite l x) ≤ 3 := by
    rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
    exact (mul_le_of_le_one_left dist_nonneg (by rw [one_div]; exact ratio_one l)).trans
      (mem_filter.mp he).2
  exact (dist_triangle _ (scaledSite l x) _).trans
    ((add_le_add y (address_corner l M A i)).trans (by norm_num))

def InCell (φ : Placement Γ (Cells.fine l M)) (q : Γ → Scaled l M) (ρ : ℝ)
    (x : Site M) (b : ℝ) (f : Field (Cells.fine l M) → ℂ) :=
  ∃ X : Series Γ, ‖X‖ ≤ b ∧ Local X q (scaledSite l (start l x)) 16 (onLinks φ ρ f)

variable {φ : Placement Γ (Cells.fine l M)} {q : Γ → Scaled l M}
  {u v : Field (Cells.fine l M) → ℂ}

lemma InCell.weaken (p : InCell φ q ρ x b u) (e : b ≤ c) : InCell φ q ρ x c u := by
  obtain ⟨X,h,w⟩ := p
  exact ⟨X,h.trans e,w⟩

lemma InCell.scale (p : InCell φ q ρ x b u) (z : ℂ) :
    InCell φ q ρ x (‖z‖*b) (fun U => z*u U) := by
  obtain ⟨X,h,d,w⟩ := p
  refine ⟨atom 0 z * X,(norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _) |>.trans_eq (by rw [norm_atom])),?_,?_⟩
  · intro a ha
    rw [map_mul,d]
    have e : evaluate (unitPoint a ha) (atom 0 z) = z := by
      change Evaluation.test _ _ = _
      rw [basis_eval,Value.zero,one_mul]
    rw [e]; rfl
  · exact fun a y g => congrArg (z * ·) (w a y g)

lemma InCell.sub (p : InCell φ q ρ x b u) (t : InCell φ q ρ x c v) :
    InCell φ q ρ x (b+c) (fun U => u U-v U) := by
  obtain ⟨X,h,d,w⟩ := p
  obtain ⟨Y,k,e,z⟩ := t
  refine ⟨X-Y,(norm_sub_le ..).trans (add_le_add h k),?_,?_⟩
  · intro a ha
    rw [map_sub,d,e]; rfl
  · exact fun a y g => congrArg₂ (· - ·) (w a y g) (z a y g)

#print axioms address_parent
#print axioms address_corner
#print axioms local_fine
#print axioms InCell.weaken
#print axioms InCell.scale
#print axioms InCell.sub

end YMCS.Marked.XJ.Match.Compatible
