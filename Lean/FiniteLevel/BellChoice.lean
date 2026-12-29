import BellCentral
/-!
# One choice of couplings for every physical shape and refinement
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

theorem all_shapes {r : I → ℝ} (q : Family lmt W b L) (e : 0 < w)
    (j : ∀ᶠ i in lmt, Peak (W i) k (b i) D w (r i))
    (v : Family lmt U (fun i => b i*r i) H) :
    Central lmt U k (fun i => b i*r i) (knob k D w/3) := by
  refine ⟨v.good.mono (fun i m => (step_pos _ m.2.pos (div_pos (knob_pos k D e)
    (by norm_num : (0:ℝ)<3))).le),step_ratio v _,?_⟩
  intro x y
  apply mem_iff_ultrafilter.mpr
  intro f d
  have z := j.filter_mono d
  obtain ⟨u,l,t⟩ := settled f (z.mono fun i m => m.in_band)
  have a := family_resize (refine_family q d) t (zero_lt_one.trans_le l.1)
  exact ((central_at_peak a e z).transfer (knob_pos _ _ e) a (refine_family v d)).cost x y

def unitShape : Period := fun _ => 1

lemma unit_live : unitShape ∈ sizes := fun _ => one_pos

theorem calibrate (k : ℤ) (e : 0 < w) (h : w ≤ 1) :
    ∃ (a : ℝ) (r : ℝ → ℝ), 0 < a ∧ (∀ β, r β ∈ Set.Icc 1 (1+w)) ∧
      ∀ {J : Type} {f : Filter J} {b : J → ℝ} {U : J → Shape} {H : Period},
        Tendsto b f atTop → Family f U (fun i => b i * r (b i)) H →
          Central f U k (fun i => b i * r (b i)) a := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  have r (β : ℝ) : ∃ x ∈ Set.Icc 1 (1+w),
      Band (alternative β unitShape) β → Peak (alternative β unitShape) k β D w x := by
    by_cases u : Band (alternative β unitShape) β
    · obtain ⟨x,j⟩ := peak u p k e h
      exact ⟨x,j.in_band,fun _ => j⟩
    exact ⟨1,⟨le_rfl,by linarith⟩,fun z => False.elim (u z)⟩
  choose g a s using r
  refine ⟨knob k D w/3,g,div_pos (knob_pos _ _ e) (by norm_num),a,?_⟩
  intro J f b U H t v
  have q := provide t unit_live
  exact all_shapes (r:=fun i => g (b i)) q e ((band_limit q).mono fun _ z => s _ z) v

#print axioms all_shapes
#print axioms unit_live
#print axioms calibrate
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
