import CloverTranslation
import CellInversion
import CellSwap

/-! A proper half-turn fixing one coordinate direction. Reflect the other
two through half-integer centers so that antiperiodic seams stay put. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
open scoped ComplexConjugate
namespace Half
variable (k₀ : Axis)

def mirror (x : Site N) : Site N := fun i => if i=k₀ then x i else -x i - 1

lemma invol (x : Site N) : mirror k₀ (mirror k₀ x) = x := by
  funext i
  by_cases e : i=k₀ <;> simp [mirror,e]

def pointMap : Site N ≃ Site N := ⟨mirror k₀,mirror k₀,invol k₀,invol k₀⟩

def negAxis (i : Axis) : Bool := decide (i ≠ k₀)

def root (x : Site N) (i : Axis) := back (mirror k₀ x) i (negAxis k₀ i)

lemma root_stays (x : Site N) : root k₀ x k₀ = mirror k₀ x := by
  simp [root,negAxis,back]

lemma step_along (x : Site N) :
    mirror k₀ (step x k₀) = step (mirror k₀ x) k₀ := by
  funext j
  by_cases e : j=k₀ <;> simp [mirror,step,e]

lemma step_across {i : Axis} (e : i ≠ k₀) (x : Site N) :
    mirror k₀ (step x i) = mirror k₀ x - Pi.single i 1 := by
  funext j
  by_cases b : j=i
  · subst j
    simp [mirror,step,e]
    abel
  simp [mirror,step,b]

lemma root_across {i : Axis} (e : i ≠ k₀) (x : Site N) :
    root k₀ x i = mirror k₀ (step x i) := by
  simp [root,back,negAxis,e,step_across k₀ e]

lemma root_step {i : Axis} (e : i ≠ k₀) (x : Site N) :
    step (root k₀ x i) i = mirror k₀ x := by
  rw [root_across k₀ e,step_across k₀ e,step,sub_add_cancel]

lemma root_twice (x : Site N) (i : Axis) : root k₀ (root k₀ x i) i = x := by
  by_cases e : i=k₀
  · subst i
    rw [root_stays,root_stays,invol]
  rw [root_across k₀ e,root_step k₀ e,invol]

lemma seam_end {n : ℕ} [NeZero n] (x : ZMod n) : x.val+1=n ↔ x+1=0 := by
  have a : x.val < n := ZMod.val_lt _
  constructor
  · intro h
    have q := congrArg (Nat.cast : ℕ → ZMod n) h
    simpa using q
  intro h
  have v := congrArg ZMod.val h
  rw [ZMod.val_zero,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod] at v
  by_contra e
  rw [Nat.mod_eq_of_lt (show x.val+1 < n by omega)] at v
  omega

lemma same_seam (x : Site N) (i : Axis) : seam (root k₀ x i) i = seam x i := by
  by_cases e : i=k₀
  · subst i
    simp [root_stays,seam,mirror]
  rw [root_across k₀ e,step_across k₀ e]
  simp only [seam,seam_end,Pi.sub_apply,Pi.single_eq_same,sub_add_cancel,
    mirror,if_neg e,sub_eq_zero,neg_eq_iff_eq_neg,add_eq_zero_iff_eq_neg]

def rolled (U : Field N) : Field N := fun a => U (root k₀ a.1 a.2,a.2)
def maybeInv (i : Axis) (x : SU) := if i=k₀ then x else x⁻¹
def rotateLinks (U : Field N) : Field N := fun a => maybeInv k₀ a.2 (rolled k₀ U a)

lemma perm_law : MeasurePreserving (rolled (N := N) k₀) (prior N) (prior N) := by
  unfold prior
  refine Bridge.preserve (by unfold rolled; fun_prop) rfl (fun _ _ => rfl) ?_
  intro U
  exact ⟨rolled k₀ U,funext fun a => by simp [rolled,root_twice]⟩

lemma rotate_law : MeasurePreserving (rotateLinks (N := N) k₀) (prior N) (prior N) := by
  let f := fun a : Site N × Axis => maybeInv k₀ a.2
  have m (a : Site N × Axis) : MeasurePreserving (f a) haar haar := by
    by_cases h : a.2=k₀
    · rw [show f a = id from funext fun u => by simp [f,maybeInv,h]]
      exact MeasurePreserving.id haar
    rw [show f a = (fun u : SU => u⁻¹) from funext fun u => by simp [f,maybeInv,h]]
    exact Bridge.Strip.inverse_law
  have u : MeasurePreserving (fun U : Field N => fun a => f a (U a)) (prior N) (prior N) := by
    refine ⟨measurable_pi_lambda _ (fun i => (m i).measurable.comp (measurable_pi_apply _)),?_⟩
    unfold prior
    rw [Measure.pi_map_pi (μ := fun _ => haar) (f := f)
      (fun i => (m i).measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun i => (m i).map_eq)
  exact u.comp (perm_law k₀)

end Half

end YMCS.Marked
end
