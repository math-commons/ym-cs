import CloverShellLayoutRectangle
/-! The real diagonal subtraction is controlled by the actual physical distance to its reference periods. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def referenceArm (L : Period) : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun q => q.ref.val,fun q => q.ref_count,1,one_pos,old_length (r:=id) (L:=L) tendsto_id⟩

lemma original_arm (h : L ∈ sizes) (q : Mesh 1) (k : ℤ) (p : Label) :
    armMean (physicalArm h 2) (physicalArm h 0) (physicalArm h 1) k p q =
      target (beta 1 q.a) k p (0 : Site q.sides) := by
  unfold armMean
  change target _ _ _ (0 : Site (dim (q.sides 2).val (q.sides 0).val (q.sides 1).val)) = _
  rw [identity_dim]

lemma reference_arm (L : Period) (q : Mesh 1) (k : ℤ) (p : Label) :
    armMean (referenceArm L) (referenceArm L) (referenceArm L) k p q =
      center (beta 1 q.a) k q.ref p := by
  have z : dim q.ref.val q.ref.val q.ref.val = cube q.ref := identity_dim (cube q.ref)
  unfold armMean
  change target _ _ _ (0 : Site (dim q.ref.val q.ref.val q.ref.val)) = _
  rw [z]
  rfl

def discrepancy (q : Mesh 1) :=
  let D := fun j => |lengths q j - q.a*q.ref.val|
  D 2 + D 0 + D 1

theorem diagonal_change (k : ℤ) (h : L ∈ sizes) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      |firstReal k q| * q.a^3 ≤ K * discrepancy q := by
  let R := referenceArm L
  obtain ⟨K,p,w⟩ := rectangle_change (physicalArm h 2) R (physicalArm h 0) (physicalArm h 1) R R k
  refine ⟨K,p,?_⟩
  filter_upwards [w] with q t
  unfold R at t
  rw [original_arm,reference_arm] at t
  rw [firstReal,abs_div,abs_of_pos (pow_pos q.pos _),div_mul_cancel₀ _ (pow_pos q.pos _).ne',
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans t

end Unpaired

end YMCS.Marked.Shell
end
