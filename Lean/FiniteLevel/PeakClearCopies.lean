import PeakClearSeparation
/-!
# Physical fields realizing the separated face arrays at a bounded price
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

theorem copies (o : Site M) (R : ℝ) (cap : Cap U h) (link : LinkCap U h b)
    (hh : 0 < h) (hs : h ≤ 1) (hb : 0 < b) (sm : b*h ≤ 1) :
    ∃ Y₀ W, Edit o h (R+8) (4*b) (fadeCost b) 1 Y₀ ∧
      Edit o h (R+8) (4*b) (fadeCost b) U W ∧
      Separated o h R (dual U h) (dual Y₀ h) (dual W h) := by
  let χ := curtain o h (R+1)
  let ζ := fun x => 1 - curtain o h (R+5) x
  have m : Mask h χ := (curtain_masks o hh (R+1)).1
  have e : Mask h ζ := (curtain_masks o hh (R+5)).2
  have p (x : Site M) (i : Axis) (a : R+2 < radius h o x) :
      fade U (b*h) χ (x,i) = 1 := by
    change part _ (curtain o h (R+1) x) _ = _
    rw [curtain_zero (by linarith),part_zero]
  have q₀ (x : Site M) (i : Axis) (a : R+7 < radius h o x) :
      fade U (b*h) ζ (x,i) = U (x,i) := by
    change part _ (1-curtain o h (R+5) x) _ = _
    rw [curtain_zero (by linarith),sub_zero,part_one]
  refine ⟨_,_,⟨fun x i a => p x i (by linarith),m.fade_link link hh hb sm,
    m.fade_cap link cap hh hb sm⟩,⟨fun x i a => q₀ x i (by linarith),
    e.fade_link link hh hb sm,e.fade_cap link cap hh hb sm⟩,
    separate hh hs ?_ p ?_ q₀⟩
  · intro x i a
    change part _ (curtain o h (R+1) x) _ = _
    rw [curtain_one a,part_one]
  intro x i a
  change part _ (1-curtain o h (R+5) x) _ = _
  rw [curtain_one a,sub_self,part_zero]

#print axioms copies

end YMCS.Peak.Lattice
