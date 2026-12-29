import PhysicalCompare
/-!
# Relative coupling shifts preserving both physical tori
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

def diskSize (N M : Shape) (β c : ℝ) := fraction N M * widthAt N β c

lemma disk_eq (N M : Shape) (β c : ℝ) :
    diskSize N M β c = β / (96 * exp c * (V N + V M)) := by
  have u := Vpos N
  change V N / (V N + V M) * (β/(96*exp c*V N)) = _
  field_simp

lemma symmetric (N M : Shape) (β c : ℝ) : diskSize N M β c = diskSize M N β c := by
  rw [disk_eq,disk_eq,add_comm (V M)]

lemma disk_pos (N M : Shape) (a : 0 < β) (c : ℝ) : 0 < diskSize N M β c :=
  mul_pos (frac_pos _ _) (width_pos _ a _)

theorem Family.adjust (q : Family lmt W b L) (g : I → ℝ) (y : Tendsto g lmt (𝓝 1)) :
    Family lmt W (fun i => b i * g i) L := by
  refine ⟨q.live,q.escapes.atTop_mul_pos one_pos y,q.parity,fun a => ?_⟩
  have t := (q.spans a).div y one_ne_zero
  rw [div_one] at t
  exact t.congr (fun i => by rw [Pi.div_apply]; ring)

def changed (N M : Shape) (β c t : ℝ) := β + diskSize N M β c * t

theorem Family.shift (q : Family lmt W b L) (U : I → Shape) (c t : ℝ) :
    Family lmt W (fun i => changed (W i) (U i) (b i) c t) L := by
  have y : Tendsto (fun i => (t/(96*exp c)) / (V (W i) + V (U i))) lmt (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => le_add_of_nonneg_right (Vpos (U i)).le) q.large)
  have u := y.const_add 1
  rw [add_zero] at u
  have e : (fun i => changed (W i) (U i) (b i) c t) =
      fun i => b i * (1 + t/(96*exp c) / (V (W i)+V (U i))) := by
    funext i
    rw [changed,disk_eq,← div_div]
    ring
  rw [e]
  exact q.adjust _ u

theorem Family.shift_right (w : Family lmt U b H) (W : I → Shape) (c t : ℝ) :
    Family lmt U (fun i => changed (W i) (U i) (b i) c t) H := by
  have e : (fun i => changed (W i) (U i) (b i) c t) =
      fun i => changed (U i) (W i) (b i) c t := by
    funext i
    rw [changed,changed,symmetric]
  rw [e]
  exact w.shift _ _ _

#print axioms symmetric
#print axioms Family.adjust
#print axioms Family.shift
#print axioms Family.shift_right

end Physical

end YMCS.Marked.FiniteLevel.Flow
