import CloverShellCoarseProducts
/-! Recover fully normalized time-separated products from tori with sparse last counts. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

theorem sparse_spots (v : SparseScale L M (3*n) (h+1)) (l : ℕ) (p : Fin n → Label)
    (e : ∀ᶠ q in approach thermalNode L, Margin S T q (x q) (y q))
    (u : ∀ W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L), W.size = S.size →
      (∀ q, M q ∣ W.len q) → (∀ᶠ q in approach thermalNode L, Margin W T q (x q) (y q)) →
      Tendsto (fun q => localRead l p (spotGrid W A E q (x q) (y q))) (approach thermalNode L) (𝓝 z)) :
    Tendsto (fun q => localRead l p (spotGrid S A E q (x q) (y q))) (approach thermalNode L) (𝓝 z) := by
  have w := sparse_recovery v.pos (R:=residueStart S M) (fun _ => toMultiple_le _ _)
    (products_flat S T A E v l p e) (z:=z) (by
      intro j
      have a := u (regularArm S v j) (regular_size _ _ _) (regular_dvd _ _ _)
        (e.mono fun q t => margin_advance S T (v.near (near_progression (R:=residueStart S M)
          (fun _ => toMultiple_le _ _) j)) 1 q t)
      refine a.congr fun q => ?_
      simp only [periodProduct,spot_read,regular_len,Nat.add_comm (S.len q)]) (near_zero M)
  simp only [periodProduct,zero_add] at w
  simp only [spot_read]
  exact w
end Unpaired

end YMCS.Marked.Shell
end
