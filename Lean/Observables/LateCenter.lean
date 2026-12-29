import LongSharp

/-!
# Subtracting the measured mean before a change of period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open WilsonSlice TimeCycle Plane Strip
variable {β : ℝ} {k : ℤ} {Q : Field N → ℂ}

lemma change_center (b : 0 ≤ β) (k : ℤ) (f : Continuous Q) :
    (innerRP β k (XJ.Match.center β k Q) (XJ.Match.center β k Q)).re =
      (innerRP β k Q Q).re - ‖expectation β k Q‖^2 := by
  let z := expectation β k Q
  have h : Continuous (XJ.Match.center β k Q) := f.sub continuous_const
  have u : innerRP β k (XJ.Match.center β k Q) (XJ.Match.center β k Q) =
      innerRP β k (XJ.Match.center β k Q) Q := by
    change innerRP β k _ (fun U => Q U - z) = _
    rw [inner_sub_right β k f continuous_const h,center_orth b k f,sub_zero]
  have g : innerRP β k (fun _ => z) Q = (‖z‖ : ℂ)^2 := by
    rw [XJ.Match.Cross.Jet.hermitian _ _ continuous_const f]
    unfold innerRP
    simp only [mul_comm _ (conj z)]
    rw [Shell.LocalPhase.expect_factor]
    change conj (conj z * z) = _
    rw [map_mul,starRingEnd_self_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    norm_cast
  rw [u]
  change (innerRP β k (fun U => Q U - z) Q).re = _
  rw [inner_sub_left β k f continuous_const f,g,Complex.sub_re,← Complex.ofReal_pow,
    Complex.ofReal_re]

lemma changed_average (b : 0 ≤ β) (l a b₀ r s : ℕ) {F : Port a b₀ r → ℂ}
    (f : Continuous F) (z : ℂ) :
    LengthChange.avg (LengthChange.count a b₀ r s) β l (fun U => F U-z) =
      LengthChange.avg (LengthChange.count a b₀ r s) β l F - z := by
  let N := rect a b₀ r s
  let e := LengthChange.count a b₀ r s
  have v : Continuous (LengthChange.front (N:=N) e) :=
    (show Continuous (fun a : Ribbon N (r+1+s) =>
      Strip.left (m:=r) (n:=s) rfl (openAt a)) by unfold Strip.left openAt; fun_prop).comp (slices_cont e)
  have t := lin_sub β (l:ℤ) (f.comp v) (continuous_const (y:=z))
  rw [normalized b] at t
  exact t.symm

#print axioms change_center
#print axioms changed_average

end YMCS.Marked.InfiniteBox.Cylinder
