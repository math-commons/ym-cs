import RectIsometry
import DeckChange
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm

variable {a : Rect M N} (w : Translation a)
    {D₀ : Field (fine l N) → ℝ} {Z : Field (fine l N)}
    (P : Form (Slice.bare l N τ D₀ V Z))
    (Q : Form (Slice.bare l N τ D₀ (w.roll V) ((w.finer l).roll Z)))
    (same : ∀ᶠ U in 𝓝 Z, D₀ ((w.finer l).roll U) = D₀ U)


include same in
theorem Translation.exchange_op (x : Space2 l N) :
    Q.op (w.permute l x) = w.permute l (P.op x) := by
  have g : ∀ᶠ y in 𝓝 (0 : Space2 l N),
      Slice.bare l N τ D₀ (w.roll V) ((w.finer l).roll Z) (w.permute l y) =
      Slice.bare l N τ D₀ V Z y := by
    filter_upwards [(at_displaced Z).eventually same] with y h
    rw [Slice.bare,Slice.bare,show (w.permute l y).ofLp = y.ofLp ∘ w.alias l from rfl,
      w.roll_displace,h,w.roll_distance]
  exact transport_second P.op (w.onto _) w.isometry g P.symm Q.symm P.second Q.second x

include same in
theorem Translation.exchange_det : LinearMap.det Q.op = LinearMap.det P.op := by
  let S := w.permute l
  let T : Space2 l N →ₗ[ℝ] Space2 l N := {
    toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ (w.alias l).symm)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have r : S.comp T = 1 := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    exact congrArg x.ofLp ((w.alias l).symm_apply_apply i)
  have d := congrArg LinearMap.det r
  rw [LinearMap.det_comp,map_one] at d
  have k : Q.op.comp S = S.comp P.op := LinearMap.ext (w.exchange_op P Q same)
  have y := congrArg LinearMap.det k
  rw [LinearMap.det_comp,LinearMap.det_comp] at y
  apply mul_right_cancel₀ (show LinearMap.det S ≠ 0 from left_ne_zero_of_mul
    (d.trans_ne one_ne_zero))
  exact y.trans (mul_comm _ _)

include same in
theorem Translation.exchange_offset (t : ℝ) (x : Modes l N) :
    Slice.offset Q t (x ∘ w.alias l) = w.permute l (Slice.offset P t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (functions P.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
    (w.exchange_op P Q same) (WithLp.toLp 2 x))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
