import CloverShellCoarseCompare
/-! Lift all six lengths from common blocks whose lattice size can grow with the cutoff. -/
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
variable {M J R : Mesh 1 → ℕ} {h l : ℕ} {z : ℂ}
variable (S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def MultipleCounts (M : Mesh 1 → ℕ) :=
  (∀ q, M q ∣ S.len q) ∧ (∀ q, M q ∣ A.len q) ∧ (∀ q, M q ∣ E.len q)

theorem sparse_lift (l : ℕ) (a : SparseScale L M 3 (h+1))
    (v : ∀ S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
      rect_size S A E = L → rect_size U V W = (fun _ => 1) →
      MultipleCounts S A E M → MultipleCounts U V W M →
      Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 z))
    (w : rect_size S A E = L) (r : rect_size U V W = (fun _ => 1)) :
    Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 z) := by
  rw [pair_eq]
  apply regular_compare S A E a _ l
  intro i j k
  let X := regularArm S a i
  let Y := regularArm A a j
  let Z := regularArm E a k
  have h := regular_compare U V W a (armResponse X Y Z l (diag 0)) l (z:= -z) (by
    intro d e f
    have u := v X Y Z (regularArm U a d) (regularArm V a e) (regularArm W a f)
      (by simp only [X,Y,Z,rect_size,regular_size]; exact w)
      (by simp only [rect_size,regular_size]; exact r)
      ⟨regular_dvd S a i,regular_dvd A a j,regular_dvd E a k⟩
      ⟨regular_dvd U a d,regular_dvd V a e,regular_dvd W a f⟩
    rw [pair_eq] at u
    exact u.neg.congr fun q => by simp only [Pi.sub_apply,neg_sub])
  have c := h.neg
  rw [neg_neg] at c
  exact c.congr fun q => by simp only [Pi.sub_apply,neg_sub,X,Y,Z]
end Unpaired

end YMCS.Marked.Shell
end
