import CloverShellSmoothPair
/-! Lift both endpoints of the signed diagonal difference out of the prescribed counts. -/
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
variable (S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem pair_lift (l m : ℕ) (b : Axis → ℕ) (a : 0 < m) {z : ℂ}
    (v : ∀ S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
      rect_size S A E = L → rect_size U V W = (fun _ => 1) →
      AlignedCounts S A E m b → AlignedCounts U V W m b →
      Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 z))
    (w : rect_size S A E = L) (r : rect_size U V W = (fun _ => 1)) :
    Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 z) := by
  rw [pair_eq]
  apply stride_compare S A E _ l m b a
  intro i j k
  let X := residueArm S m (b 2) i
  let Y := residueArm A m (b 0) j
  let Z := residueArm E m (b 1) k
  have h := stride_compare U V W (armResponse X Y Z l (diag 0)) l m b a (z:= -z) (by
    intro d e f
    have u := v X Y Z (residueArm U m (b 2) d) (residueArm V m (b 0) e) (residueArm W m (b 1) f)
      (by simp only [X,Y,Z,rect_size,residue_size]; exact w)
      (by simp only [rect_size,residue_size]; exact r)
      ⟨residue_count S a _ i,residue_count A a _ j,residue_count E a _ k⟩
      ⟨residue_count U a _ d,residue_count V a _ e,residue_count W a _ f⟩
    rw [pair_eq] at u
    exact u.neg.congr fun q => by simp only [Pi.sub_apply,neg_sub])
  have c := h.neg
  rw [neg_neg] at c
  exact c.congr fun q => by simp only [Pi.sub_apply,neg_sub,X,Y,Z]
end Unpaired

end YMCS.Marked.Shell
end
