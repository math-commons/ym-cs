import CloverShellSmoothStrideFull
/-! Higher products at unrestricted time counts follow from the same products at times in any fixed residue class, with a free macroscopic seam. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

theorem spot_stride {l : ℕ} {p : Fin n → Label} {z : ℂ} (b : ℕ) (a : 0 < m)
    (v : ∀ W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L), W.size = S.size →
      (∀ q, ∃ t, W.len q = b+m*t) → (∀ᶠ q in approach thermalNode L, Margin W T q (x q) (y q)) →
      Tendsto (fun q => localRead l p (spotGrid W A E q (x q) (y q))) (approach thermalNode L) (𝓝 z)) :
    SpotCounts S T A E 1 l p x y z := by
  intro W w _ e
  simp only [spot_read]
  let H := fun (q : Mesh 1) j => productsAt l q (A.len q) (E.len q) (x q) (y q) p
      (W.len q+j*residueStep W m b q)
  have f : Flat (approach thermalNode L) (3*n+1) H := by
    intro j
    simp only [H,progression]
    exact products_limit (advanceArm W (residue_small W m b).1 j) T A E l p
      (m:=m+b) (fun q => by unfold residueStep; omega)
      (e.mono fun q t => margin_advance W T _ _ q t)
  have h := stride_recovery f a 1 (z:=z) (by
    intro j
    have d := v (residueArm W m b j) ((residue_size W m b j).trans w) (residue_count W a b j)
      (e.mono fun q t => margin_advance W T _ _ q t)
    simp only [spot_read] at d
    exact d) 0
  simpa only [H,zero_mul,add_zero] using h
end Unpaired

end YMCS.Marked.Shell
end
