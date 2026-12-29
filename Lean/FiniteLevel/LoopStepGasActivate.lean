import LoopStepGasFinite
/-!
# Uniform activation for the normalized finite tensor gas
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {s : List ι} {P : ι → Piece E V κ} {z : ℝ → ι → ℂ}
  {w : ι → ℂ} {a L d b : ℝ} {f : Reading E V} {J : ι → Finset E}

def Strict (a L : ℝ) (P : ι → Piece E V κ) (z : ι → ℂ) (s : List ι)
    (f : Reading E V) :=
   ∀ t : List ι, t.Sublist s → ∀ B v, ‖pack P z t f B v‖ < L * Real.exp (a*B.card)

theorem Strict.pool (c : Strict a L P (z 0) s f) : Pool a L P (z 0) s f :=
  fun t h B v => (c t h B v).le

set_option maxHeartbeats 800000 in
theorem activated [Finite E] [Finite V]
    (u : ∀ t i, HasDerivAt (fun r => z r i) (w i) t)
    (init : Strict a L P (z 0) s f)
    (l : 0 < L) (m : 0 < d) (n : 0 ≤ b) (p : a + 2*b ≤ 1)
    (clean : ∀ i ∈ s, w i ≠ 0 → Clear (P i) (J i) f)
    (pay : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ B,
      (s.map (bill P w (z t) J s B)).sum ≤ d + b*B.card) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Strict (a+2*b*t) (envelope L d t) P (z t) s f := by
  let T := {x : List ι // x ∈ s.sublists}
  haveI : Finite T := s.sublists.finite_toSet.to_subtype
  let X := T × Finset E × (E → V)
  let G (x : X) (t : ℝ) := pack P (z t) x.1.1 f x.2.1 x.2.2
  let Y (x : X) := L * Real.exp (a*x.2.1.card)
  let c (x : X) := d+b*x.2.1.card
  have pos (x : X) : 0 < Y x := mul_pos l (Real.exp_pos _)
  have cp (x : X) : 0 < c x := add_pos_of_pos_of_nonneg m (mul_nonneg n (by positivity))
  have g (x : X) (t : ℝ) : HasDerivAt (G x)
      (change P w x.1.1 (pack P (z t) x.1.1 f) x.2.1 x.2.2) t :=
    pack_derivative P x.1.1 f (u t) x.2.1 x.2.2
  have h (x : X) : Continuous (G x) :=
    continuous_iff_continuousAt.mpr (fun t => (g x t).continuousAt)
  have first (x : X) : ‖G x 0‖ < Y x :=
    init _ (List.mem_sublists.mp x.1.2) _ _
  suffices ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : X, ‖G x t‖ < envelope (Y x) (c x) t by
    intro t ht r hr B v
    rw [← envelope_eq]
    exact this t ht (⟨r,List.mem_sublists.mpr hr⟩,B,v)
  apply activate_finite G Y c pos cp h first
  intro t ht active x
  have zt : Pool (a+2*b*t) (envelope L d t) P (z t) s f := by
    intro r hr B v
    rw [← envelope_eq]
    exact active (⟨r,List.mem_sublists.mpr hr⟩,B,v)
  have h₀ : 0 ≤ envelope L d t := (mul_pos l (Real.exp_pos _)).le
  have ht₀ : a+2*b*t ≤ 1 := le_trans (add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity) ht.2)) p
  have k := List.mem_sublists.mp x.1.2
  have e := (zt.sublist k).response (w:=w) (J:=J) h₀ ht₀
    (fun i r => clean i (k.subset r)) x.2.1 x.2.2
  have charge := (bill_mono P w (z t) J x.2.1 k).trans (pay _ ht _)
  refine ⟨(g x t).differentiableAt,?_⟩
  rw [(g x t).deriv]
  unfold Y c
  rw [envelope_eq,← mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right charge h₀)
    (Real.exp_pos _).le)

end Gas

end Step

#print axioms Step.Gas.Strict.pool
#print axioms Step.Gas.activated

end YMCS.Torus.WilsonLoop.Time
