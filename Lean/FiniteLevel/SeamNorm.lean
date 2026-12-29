import SeamWall
/-!
# Normalized reflection comparison for arbitrary real half observables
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
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}

theorem reflected (a : Left cut F) (b : Left cut G) (y : OnWall cut Y)
    (k : ℤ) (p : 0 ≤ β) :
    2 * ‖probe β k Y (F * mirror cut G)‖ ≤
      (probe β k 1 (F * mirror cut F)).re + (probe β k 1 (G * mirror cut G)).re := by
  have h := strong cut k (face β Y (F * mirror cut G)) (face β 1 (F * mirror cut F))
    (face β 1 (G * mirror cut G)) (by
      intro B
      refine ⟨block cut β F B,block cut β G B,↑(cut.seamWeight β B)*Y B,cut.seamWeight β B,
        block_cont _ _ _ _,block_cont _ _ _ _,?_,factor a b y β B,?_,?_⟩
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (seam_nn _ _ _)]
        exact mul_le_of_le_one_right (seam_nn _ _ _) (y.1 B)
      · intro U V
        simpa only [ContinuousMap.one_apply,mul_one] using factor a a (wall_one cut) β B U V
      intro U V
      simpa only [ContinuousMap.one_apply,mul_one] using factor b b (wall_one cut) β B U V)
  obtain ⟨t,r⟩ := strict_trace N p k
  rw [unnormalized p,unnormalized p,unnormalized p,t,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos r,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← mul_add,mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ r).mp h

def form (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (F : Test N) :=
  (probe β k 1 (F * mirror cut F)).re

lemma flip (cut : SiteCut.Cut N) (F : Test N) :
    mirror cut (mirror cut F) = F := by ext; simp only [mirror_apply,cut.mirror_twice]

lemma one (N : Shape) (k : ℤ) (p : 0 ≤ β) : probe (N:=N) β k 1 1 = 1 := by
  rw [plain,expectation]
  simp only [ContinuousMap.one_apply,Complex.ofReal_one,mul_one]
  exact div_self (Mirror.Perturb.nonzero N k p)

lemma either (a : Left cut F ∨ Left cut (mirror cut F)) (y : OnWall cut Y)
    (k : ℤ) (p : 0 ≤ β) :
    2 * ‖probe β k Y F‖ ≤ form cut β k F + 1 := by
  unfold form
  rcases a with u|v
  · simpa only [map_one,mul_one,one N k p,Complex.one_re] using
      reflected u (left_one cut) y k p
  have h := reflected (left_one cut) v y k p
  rw [flip,one_mul,map_one,mul_one,one N k p,Complex.one_re,mul_comm (mirror cut F),
    add_comm] at h
  exact h

#print axioms reflected
#print axioms flip
#print axioms one
#print axioms either

end Seam

end YMCS.Marked.FiniteLevel.Flow
