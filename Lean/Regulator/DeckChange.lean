import DeckDescentGerm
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

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
    (hp : ∀ i, (p i).1 = a.slot i)
    {D₀ : Field (fine l N) → ℝ} {Z : Field (fine l N)}
    (P : Form (Slice.bare l N τ D₀ V Z))
    (Q : Form (Slice.bare l N τ D₀ (a.roll V) ((a.finer l).roll Z)))
    (same : ∀ᶠ U in 𝓝 Z, D₀ ((a.finer l).roll U) = D₀ U)


include hp in
lemma Double.exchange_twice (x : Space2 l N) : exchange p (exchange p x) = x := by
  apply PiLp.ext
  intro i
  exact congrArg x.ofLp ((a.twins p hp).twice i)

include hp same in
theorem Double.exchange_op (x : Space2 l N) :
    Q.op (exchange p x) = exchange p (P.op x) := by
  have g : ∀ᶠ y in 𝓝 (0 : Space2 l N),
      Slice.bare l N τ D₀ (a.roll V) ((a.finer l).roll Z) (exchange p y) =
      Slice.bare l N τ D₀ V Z y := by
    filter_upwards [(at_displaced Z).eventually same] with y h
    rw [Slice.bare,Slice.bare,show (exchange p y).ofLp = y.ofLp ∘ flip p from rfl,
      a.roll_displace p hp,h,a.roll_distance]
  have h := restricted P.second Q.second 1 (L := exchange p) (by simpa using g)
  have k (y : Space2 l N) :
      inner ℝ (Q.op (exchange p x)) (exchange p y) =
      inner ℝ (exchange p (P.op x)) (exchange p y) := by
    rw [a.turn_isometry p hp]
    have u := h (x+y)
    rw [map_add,expand Q.symm,expand P.symm,h x,h y] at u
    linarith only [u]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  have w := k (exchange p (Q.op (exchange p x)-exchange p (P.op x)))
  rw [a.exchange_twice p hp] at w
  rw [inner_sub_left]
  exact sub_eq_zero.mpr w

include hp same in
theorem Double.exchange_det : LinearMap.det Q.op = LinearMap.det P.op := by
  have g : (exchange p).comp (exchange p) = 1 := LinearMap.ext (a.exchange_twice p hp)
  have w : Q.op = (exchange p).comp (P.op.comp (exchange p)) := by
    apply LinearMap.ext
    intro x
    have t := a.exchange_op p hp P Q same (exchange p x)
    rw [a.exchange_twice p hp] at t
    exact t
  have h := congrArg LinearMap.det g
  rw [LinearMap.det_comp,map_one] at h
  rw [w,LinearMap.det_comp,LinearMap.det_comp,mul_comm (LinearMap.det P.op),← mul_assoc,h,one_mul]

include hp same in
theorem Double.exchange_offset (t : ℝ) (x : Modes l N) :
    Slice.offset Q t (x ∘ flip p) = exchange p (Slice.offset P t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (functions P.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
    (a.exchange_op p hp P Q same) (WithLp.toLp 2 x))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
