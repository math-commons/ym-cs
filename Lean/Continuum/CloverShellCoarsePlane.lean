import CloverShellCoarseCross
/-! Apply the two transverse bounds to a sewn time strip with an arbitrary number of clovers. -/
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

def Plate (r i m b : ℕ) (P : Probe → ℕ → ℝ → Prop) :=
  Across second r i b (Across first r i m P)

lemma push_time (a : Plate r i m b P f n t) :
    Plate r i m b (pushed r i 2 P) (expand r 2 i f) n t := by
  refine Across.lift a (by decide : second 2 ≠ 2) fun g j y v => ?_
  refine v.lift (by decide : first 2 ≠ 2) fun u _ _ w => ?_
  exact ⟨u,w,rfl⟩

set_option maxHeartbeats 600000 in
theorem plane_bound {H : ℝ} (p : 0 ≤ β) (h : 0 < i) (l : 0 < n)
    (c : 0 ≤ C) (d : 0 ≤ D)
    (q₁ : Admits β k m (span r i) b r i C)
    (q₀ : Admits β k (span r i) (span r i) m r i D)
    (a : Plate r i m b P f n t)
    (q : ∀ g j y, 0 < j → P g j y →
      readout β k (board r i) (fill r i g) ≤
        Real.exp (((2*i:ℕ):ℝ)^3 * (B*y + j*H))) :
    readout β k (dim (span r i) m b) (expand r 2 i f) ≤
      Real.exp (((2*i:ℕ):ℝ)*(B*t + n*(H+D+C))) := by
  let z := ((2*i:ℕ):ℝ)
  have w : 1 ≤ z := by unfold z; exact_mod_cast (show 1 ≤ 2*i by omega)
  refine weighted_across (W:=z) (B:=B) (C:=H+D) p h l c w q₁ (push_time a)
    (d_second _ _ _) (d_second (span r i) m (span r i)) (by decide : second 1 = 2) ?_
  intro g j y l₁ b₁
  have u : Across first r i m (pushed r i 1 (pushed r i 2 P)) (expand r 1 i g) j y :=
    b₁.lift (by decide : first 1 ≠ 2) (fun x _ _ v => ⟨x,v,rfl⟩)
  refine weighted_across (W:=z*z) (B:=B) (C:=H) p h l₁ d (one_le_mul_of_one_le_of_one_le w w)
    q₀ u (d_first _ _ _) (d_first (span r i) (span r i) (span r i)) (by decide : first 0 = 2) ?_
  rintro x k y l₂ ⟨_,⟨g,w,rfl⟩,rfl⟩
  rw [fill_cross,show ((2*i:ℕ):ℝ)*(z*z) = ((2*i:ℕ):ℝ)^3 by unfold z; ring]
  exact q g k y l₂ w
end Unpaired

end YMCS.Marked.Shell
end
