import CovarianceSum
import ParityTailCancel
/-!
# Cancellation between two curl covariances on the full ordered face space
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum (gap)
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

open YMCS.AnalyticHistory.Powers (Face feet)
open YMCS.Marked.XJ.Match.Compatible.Carry.Transport (plaquette)
abbrev Tags := Axis × Axis × Axis
abbrev Kernel (N : Shape) := Matrix (Face N) (Face N) ℝ

def atSite (a : Tags) (i : Site N) := plaquette i a.1 a.2.1 a.2.2

def reindex (N : Shape) : Tags × Site N ≃ Face N where
  toFun p := atSite p.1 p.2
  invFun f := ((f.1.1.2,f.2,f.1.2),f.1.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_faces (f : Face N → ℝ) :
    ∑ i, f i = ∑ a : Tags, ∑ i, f (atSite a i) := by
  rw [← Equiv.sum_comp (reindex N) f,Fintype.sum_prod_type]
  rfl

structure Cov (A c s : ℝ) (C : Kernel N) : Prop where
  sym : Cᵀ = C
  decay : ∀ x y, |C x y| ≤ A/s^3 * exp (-c * (gap (feet x) (feet y) / s))
  zero : ∀ x a, ∑ i, C x (atSite a i) = 0

def Regular (B : ℝ) (K : Kernel N) :=
  ∀ a b (x i j : Site N), |K (atSite a i) (atSite b j) - K (atSite a x) (atSite b j)| ≤
    B * √(gap x i) * (power order (gap i j) + power order (gap x j))

def single (A B c : ℝ) := 2 * B * unitMass A c *
    ((2:ℝ)^order * unitMass A c + unitCap A c * volume)

def both (A B c : ℝ) := (Fintype.card Tags : ℝ)^2 * single A B c

variable {A c B : ℝ} {s t : ℕ} {C D K : Kernel N}
variable (ha : 0 < A) (hc : 0 < c) (hb : 0 < B)
include ha hc hb

lemma both_pos : 0 < both A B c := by
  have := mass_pos ha hc
  have := cap_pos ha hc
  have := volume_pos
  unfold both single
  positivity

variable (hs : 0 < s) (h : s ≤ t) (u : Cov A c s C) (v : Cov A c t D) (k : Regular B K)
include hs h u v k

theorem one_pair (x y : Face N) (a b : Tags) :
    ((t:ℝ) + gap (feet x) (feet y))^order *
      |∑ i, ∑ j, C x (atSite a i) * K (atSite a i) (atSite b j) * D (atSite b j) y| ≤
      single A B c * √(s:ℝ) := by
  have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have st : (s:ℝ) ≤ t := by exact_mod_cast h
  have p : 0 < t := hs.trans_le h
  have tp : (0:ℝ) < t := by positivity
  have f : Decays A c s (feet x) (fun i => C x (atSite a i)) := fun i => u.decay x _
  have g : Decays A c t (feet y) (fun i => D (atSite b i) y) := by
    intro i
    dsimp only
    rw [show D (atSite b i) y = D y (atSite b i) from
      congrArg (fun M : Kernel N => M y (atSite b i)) v.sym]
    exact v.decay y _
  have z := convolution order_pos.le tp nonneg tri (fun i => bump_sum i p)
    (g.cap ha hc (sp.trans st)) (div_nonneg (cap_pos ha hc).le (by positivity))
    (g.mass ha hc (sp.trans st)) (mass_pos ha hc).le
    (mul_nonneg volume_pos.le (by positivity)) (u.zero x a)
    (fun i => mul_nonneg hb.le (Real.sqrt_nonneg (gap (feet x) i)))
    (f.moment ha hc sp st hb.le)
    (K:=fun i j => K (atSite a i) (atSite b j)) (k a b (feet x))
  refine z.trans_eq ?_
  unfold single
  field_simp

theorem two_legs (x y : Face N) :
    ((t:ℝ) + gap (feet x) (feet y))^order * |(C * K * D) x y| ≤ both A B c * √(s:ℝ) := by
  let z (a b : Tags) := ∑ i, ∑ j,
    C x (atSite a i) * K (atSite a i) (atSite b j) * D (atSite b j) y
  have eq : (C * K * D) x y = ∑ b, ∑ a, z a b := by
    simp only [Matrix.mul_apply,sum_mul]
    rw [sum_faces]
    refine sum_congr rfl fun b _ => ?_
    simp_rw [sum_faces (N:=N)]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  let p := ((t:ℝ) + gap (feet x) (feet y))^order
  have pn : 0 ≤ p := Real.rpow_nonneg (add_nonneg (by positivity) (nonneg _ _)) _
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) pn).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _b : Tags, ∑ _a : Tags, single A B c * √(s:ℝ) := by
      refine sum_le_sum fun b _ => ?_
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) pn).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun a _ => one_pair ha hc hb hs h u v k x y a b
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,both]; ring

#print axioms one_pair
#print axioms two_legs

end YMCS.CloverTail.Spatial
end
