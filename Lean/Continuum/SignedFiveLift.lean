import SignedFiveSeam
/-! Read the same insertion on a second torus by reducing link coordinates modulo the new sides. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {M : Shape}

def pullBox (F : Field N → ℂ) (V : Field M) := F (unpack (input V))

lemma Box.pull (h : Box r F) (b : ∀ j, r ≤ (M j).val) :
    Box r (pullBox F (M := M)) := by
  refine ⟨h.meas.comp (unpack_meas.comp input_cont.measurable),fun _ => h.small _,?_⟩
  intro U V e
  apply h.localize
  intro x i t
  refine e (fun d => ((x d).val : ZMod (M d).val)) i fun d => ?_
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((t d).trans_le (b d))]
  exact t d

def part (F : Field N → ℂ) (j : Fin 4) (U : Field N) : ℂ :=
  (max (coord j (F U)) 0 : ℝ)

lemma Box.part (h : Box r F) (j : Fin 4) : Box r (LocalPhase.part F j) := by
  have q : LocalPhase.part F j = (fun U : Field N => ((mask h j).f (input U) : ℂ)) := by
    funext U
    simp only [LocalPhase.part,mask,unpack_input]
  refine ⟨?_,?_,?_⟩
  · rw [q]
    exact Complex.continuous_ofReal.measurable.comp ((mask h j).meas.comp input_cont.measurable)
  · rw [q]
    intro U
    rw [Complex.norm_real,Real.norm_of_nonneg ((mask h j).pos _)]
    exact (mask h j).hi _
  intro U V b
  simp only [LocalPhase.part,h.localize _ _ b]

lemma wider {f : Probe} (a : r ≤ m) (h : block r 2 f) : block m 2 f :=
  fun U V e => h U V fun x i u v => e x i (u.trans a) (fun l => (v l).trans_le a)

lemma seam_charge (h : Box r F) (j : Fin 4) (b : ∀ d, r ≤ (M d).val)
    (a : r ≤ m) (e : (M 2).val = 2*(m+1)) (β : ℝ) (k : ℤ) :
    readout β k M (expand m 2 1 (mask h j)) =
      ‖expectation β k (doubled r (part (pullBox F (M := M)) j))‖ := by
  have g := ((h.pull b).part j).meas
  have v := translated (F := fun U => part (pullBox F (M := M)) j U *
    conj (part (pullBox F) j (reflectField U))) β k
      (g.mul (continuous_star.measurable.comp (g.comp reflect_cont.measurable))) (offset M r)
  refine Eq.trans ?_ (congrArg norm v)
  rw [readout]
  congr 2
  funext U
  rw [expand_one e (wider a (mask_local h j 2)),Complex.ofReal_mul]
  simp only [part,pullBox,mask,Complex.conj_ofReal]

lemma read_parts (h : Box r F) (M : Shape) (β : ℝ) (k : ℤ) :
    expectation β k (pullBox F (M := M)) =
      ∑ j, weights j * value β k M (mask h j) := by
  have v : pullBox F (M := M) = pieces (fun _ => 0) weights (mask h) := by
    funext U
    have y : slide 0 U = U := by funext i; simp [slide,addr]
    simpa only [pieces,Unpaired.patch,y,mask,pullBox] using (joined_coords (F (unpack (input U)))).symm
  rw [v,pieces_eq]
  have e (U : Field M) : slide 0 U = U := by funext i; simp [slide,addr]
  simp only [value,expectation,Unpaired.patch,e]

end YMCS.Marked.Shell.LocalPhase
end
