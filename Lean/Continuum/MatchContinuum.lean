import YMCSXJ
import YMCSVolume

/-! ## Path -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- Shift one local insertion in the time direction. The conjugate reflection
is taken on the whole translated insertion, with no parity assumption. -/
structure Path (N : Shape) where
  atTime : ℤ → Field N → ℂ
  cont : ∀ t, Continuous (atTime t)
  cov : ∀ t s U, atTime t (slide (clockStep N s) U) = atTime (t+s) U

lemma flip_slide (s : ℤ) (U : Field N) :
    reflectField (slide (clockStep N s) U) =
    slide (clockStep N (-s)) (reflectField U) := by
  funext ⟨x,i⟩
  by_cases h : i = 2
  · subst i
    rw [LinkRP.time]
    change (U (reflectSite x - Pi.single 2 1 + clockStep N s, 2))⁻¹ =
      reflectField U (x + clockStep N (-s),2)
    rw [LinkRP.time,reflect_clock,clock_neg]
    congr 3
    abel
  rw [LinkRP.space _ _ h]
  change U (reflectSite x + clockStep N s, i) = reflectField U (x + clockStep N (-s),i)
  rw [LinkRP.space _ _ h,reflect_clock,clock_neg,sub_neg_eq_add]

namespace Path
variable (A : Path N)

def line : Refinement.Line N where
  front := A.atTime
  back t U := conj (A.atTime t (reflectField U))
  cf := A.cont
  cb t := Complex.continuous_conj.comp ((A.cont t).comp reflect_cont)

lemma hankel (β : ℝ) (k : ℤ) : Hankel A.line β k := by
  intro t u s
  change innerRP β k (A.atTime t) (A.atTime u) =
    innerRP β k (A.atTime (t+s)) (A.atTime (u-s))
  unfold innerRP
  rw [same_expectation (slide_law (clockStep N s)) (fun U => density_slide _ U β k)
    _ (inner_cont (A.cont t) (A.cont u))]
  simp only [flip_slide,A.cov,sub_eq_add_neg]

lemma move (β : ℝ) (k : ℤ) (t u v w : ℤ) (a : t+u=v+w) :
    innerRP β k (A.atTime t) (A.atTime u) = innerRP β k (A.atTime v) (A.atTime w) := by
  have h := A.hankel β k t u (v-t)
  rw [show t+(v-t)=v by omega, show u-(v-t)=w by omega] at h
  exact h

def Safe (e : Cut N r) (u d : ℤ) : Prop :=
  ∀ j : ℤ, u-d ≤ j → j ≤ u+d → Early e (A.atTime j)

end Path

end YMCS.Marked.XJ.Match
end

/-! ## Convex -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

namespace Path
variable (A : Path N) {u v w : ℤ}

def valAt (β : ℝ) (k : ℤ) (t : ℤ) :=
  (innerRP β k (A.atTime t) (A.atTime t)).re

/-- The Jensen deficit is itself a signed reflected square. -/
theorem midpoint (β : ℝ) (k : ℤ) (u s : ℤ) :
    A.valAt β k (u-s) + A.valAt β k (u+s) - 2*A.valAt β k u =
      (innerRP β k (fun U => A.atTime (u-s) U - A.atTime (u+s) U)
        (fun U => A.atTime (u-s) U - A.atTime (u+s) U)).re := by
  have h : Continuous (fun U => A.atTime (u-s) U - A.atTime (u+s) U) := (A.cont _).sub (A.cont _)
  rw [inner_sub_left β k (A.cont _) (A.cont _) h]
  rw [inner_sub_right β k (A.cont _) (A.cont _) (A.cont _),
      inner_sub_right β k (A.cont _) (A.cont _) (A.cont _),
      A.move β k (u-s) (u+s) u u (by omega),A.move β k (u+s) (u-s) u u (by omega)]
  simp only [valAt,Complex.sub_re]
  ring

theorem convex (b : 0 ≤ β) (k : ℤ) (u s : ℤ)
    (l : Early e (A.atTime (u-s))) (h : Early e (A.atTime (u+s))) :
    2*A.valAt β k u ≤ A.valAt β k (u-s) + A.valAt β k (u+s) := by
  rw [← sub_nonneg,A.midpoint]
  exact (Complex.nonneg_iff.mp ((l.sub h).pos b k)).1

lemma doubled (β : ℝ) (k : ℤ) (u s : ℤ) :
    (innerRP β k (A.atTime (u+2*s)) (A.atTime u)).re = A.valAt β k (u+s) := by
  rw [A.move β k (u+2*s) u (u+s) (u+s) (by omega)]
  rfl

end Path

end YMCS.Marked.XJ.Match
end

/-! ## Sums -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {ι : Type} [Fintype ι]

def weigh (c : ι → ℝ) (A : ι → Field N → ℂ) (U : Field N) := ∑ j, (c j:ℂ) * A j U

lemma early_weigh (c : ι → ℝ) {A : ι → Field N → ℂ} (h : ∀ j, Early e (A j)) :
    Early e (weigh c A) := by
  exact ⟨continuous_finsetSum _ (fun j _ => continuous_const.mul (h j).1),
    fun U => sum_congr rfl fun j _ => congrArg _ ((h j).2 U)⟩

lemma inner_weigh (β : ℝ) (k : ℤ) (c : ι → ℝ) {A : ι → Field N → ℂ}
    (h : ∀ j, Continuous (A j)) (f : Continuous F) :
    innerRP β k (weigh c A) F = ∑ j, (c j:ℂ) * innerRP β k (A j) F := by
  simp only [innerRP,weigh,Finset.sum_mul,mul_assoc,← expect_factor]
  exact (sum_mean β k _ (fun j => continuous_const.mul (inner_cont (h j) f))).symm

lemma inner_avg (β : ℝ) (k : ℤ) (c : ι → ℝ) {A : ι → Field N → ℂ}
    (h : ∀ j, Continuous (A j)) (f : Continuous F) :
    (innerRP β k (weigh c A) F).re = ∑ j, c j * (innerRP β k (A j) F).re := by
  simp only [inner_weigh β k c h f,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end YMCS.Marked.XJ.Match
end

/-! ## Window -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- A time test with nonnegative, reflection-symmetric weights. The shift in
the averaging operator is twice the index to use link reflection alone. -/
structure Window (ι : Type) [Fintype ι] where
  offset : ι → ℤ
  mass : ι → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1
  flip : ι ≃ ι
  rev : ∀ j, offset (flip j) = -offset j
  even : ∀ j, mass (flip j) = mass j

namespace Window
variable {ι : Type} [Fintype ι] (W : Window ι)

def fits (d : ℤ) := ∀ j, -d ≤ 2*W.offset j ∧ 2*W.offset j ≤ d

def smear (A : Path N) (u : ℤ) :=
  weigh W.mass (fun j => A.atTime (u+2*W.offset j))

lemma early {A : Path N} {u d : ℤ} (h : A.Safe e u d) (v : W.fits d) :
    Early e (W.smear A u) := by
  refine early_weigh _ fun j => h _ ?_ ?_ <;> have := v j <;> omega

lemma average (A : Path N) (β : ℝ) (k : ℤ) (u : ℤ) :
    (innerRP β k (W.smear A u) (A.atTime u)).re =
      ∑ j, W.mass j * A.valAt β k (u+W.offset j) := by
  rw [smear,inner_avg _ _ _ (fun j => A.cont _) (A.cont _)]
  simp only [A.doubled]

lemma symmetry (A : Path N) (β : ℝ) (k : ℤ) (u : ℤ) :
    (∑ j, W.mass j * A.valAt β k (u+W.offset j)) =
      ∑ j, W.mass j * A.valAt β k (u-W.offset j) := by
  refine Fintype.sum_equiv W.flip _ _ fun j => ?_
  rw [W.even,W.rev,sub_neg_eq_add]

end Window

end YMCS.Marked.XJ.Match
end

/-! ## Dominate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

namespace Window
variable {ι : Type} [Fintype ι] (W : Window ι) {A : Path N} {u d : ℤ}

theorem mixed_lower (b : 0 ≤ β) (k : ℤ) (h : A.Safe e u d) (v : W.fits d) :
    A.valAt β k u ≤ (innerRP β k (W.smear A u) (A.atTime u)).re := by
  have t (j : ι) : W.mass j * (2*A.valAt β k u) ≤
      W.mass j * (A.valAt β k (u-W.offset j) + A.valAt β k (u+W.offset j)) := by
    have p := v j
    exact mul_le_mul_of_nonneg_left (A.convex b k u (W.offset j)
      (h _ (by omega) (by omega)) (h _ (by omega) (by omega))) (W.nonneg j)
  have z := Finset.sum_le_sum (s:=univ) (fun j _ => t j)
  rw [← Finset.sum_mul,W.total,one_mul] at z
  simp only [mul_add,Finset.sum_add_distrib] at z
  rw [← W.symmetry A β k u] at z
  rw [W.average]
  linarith only [z]

/-- A signed reflected square with a smeared source bounds the sharp one
at its center, with constant one and no dependence on the spacing. -/
theorem dominate (b : 0 ≤ β) (k : ℤ) (h : A.Safe e u d) (v : W.fits d) :
    normRP β k (A.atTime u) ≤ normRP β k (W.smear A u) := by
  have j : 0 ≤ d := by
    by_contra! m
    have : ∀ i, W.mass i = 0 := fun i => by have := v i; omega
    have q := W.total
    simp only [this,sum_const_zero] at q
    norm_num at q
  have p := h u (by omega) (by omega)
  have a := (W.mixed_lower b k h v).trans (Complex.re_le_norm _)
  have z := a.trans (rp_schwarz b k (W.early h v) p)
  rw [Path.valAt,← p.square b k,pow_two] at z
  rcases (Real.sqrt_nonneg (innerRP β k (A.atTime u) (A.atTime u)).re).eq_or_lt with s|s
  · change 0 = normRP β k (A.atTime u) at s
    rw [← s]
    exact Real.sqrt_nonneg _
  exact le_of_mul_le_mul_right z s

end Window

end YMCS.Marked.XJ.Match
end

/-! ## Physical -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

lemma shifted_H (v : Site N) (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    H β x i (slide v U) = H β (x+v) i U := by
  simp only [H,translate]
  rfl

lemma shifted_current (v : Site N) (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :
    current a β k x i (slide v U) = current a β k (x+v) i U := by
  unfold current centeredH
  rw [shifted_H,force_uniform β k i x (x+v)]

def pathC (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) : Path N where
  atTime t := current a β k (x + clockStep N t) i
  cont _ := continuous_const.mul ((H_cont _ _ _).sub continuous_const)
  cov t s U := by rw [shifted_current,clock_add,add_assoc]

def pathQ (a β : ℝ) (k : ℤ) (x : Site N) (p : Label) : Path N where
  atTime t := localQ a β k p (x + clockStep N t)
  cont _ := ((Y_continuous _ _ _).sub continuous_const).div_const _
  cov t s U := by rw [local_slide,clock_add,add_assoc]

def Path.sub (A B : Path N) : Path N where
  atTime t U := A.atTime t U - B.atTime t U
  cont t := (A.cont t).sub (B.cont t)
  cov t s U := by rw [A.cov,B.cov]

def pathR (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  (pathQ a β k x (Cyclic.diag i)).sub (pathC a β k x i)

def Room (r : ℕ) (x : Site N) (u d : ℤ) :=
  ∀ t : ℤ, u-d ≤ t → t ≤ u+d → LinkRP.margin r 2 (x + clockStep N t)

lemma room_of_margin (e : Cut N r) (h : LinkRP.margin r (d+2) x) : Room r x 0 d := by
  intro t l b
  unfold LinkRP.margin at *
  unfold Cut at e
  have s := SplitGeometry.cast_shift x (u:=t) (by omega) (by omega)
  constructor <;> omega

lemma safeC (e : Cut N r) (a β : ℝ) (k : ℤ) (i : Axis) {u d : ℤ} (h : Room r x u d) :
    (pathC a β k x i).Safe e u d :=
  fun t l p => current_early e _ _ _ _ (h t l p)

lemma safeQ (e : Cut N r) (a β : ℝ) (k : ℤ) (p : Label) {u d : ℤ} (h : Room r x u d) :
    (pathQ a β k x p).Safe e u d :=
  fun t l b => ⟨((Y_continuous _ _ _).sub continuous_const).div_const _,
    fun U => local_patch e _ _ _ _ _ (h t l b) U⟩

lemma safeR (e : Cut N r) (a β : ℝ) (k : ℤ) (i : Axis) {u d : ℤ} (h : Room r x u d) :
    (pathR a β k x i).Safe e u d :=
  fun t l b => (natural_early e a β k i (h t l b)).sub (current_early e _ _ _ _ (h t l b))

end YMCS.Marked.XJ.Match
end

/-! ## Raw -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- Homogeneity of the reflected seminorm. No positivity of the pointwise
Wilson weight is used here, and the scalar is allowed to be imaginary. -/
lemma normRP_mul (β : ℝ) (k : ℤ) (c : ℂ) (F : Field N → ℂ) :
    normRP β k (fun U => c * F U) = ‖c‖ * normRP β k F := by
  have h : innerRP β k (fun U => c * F U) (fun U => c * F U) =
      (↑(‖c‖^2):ℂ) * innerRP β k F F := by
    rw [innerRP,innerRP,← expect_factor]
    apply congrArg (expectation β k)
    funext U
    rw [map_mul,Complex.ofReal_pow,← Complex.mul_conj']
    ring
  rw [normRP,normRP,h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

variable {ι : Type} [Fintype ι]
def rawC (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  centeredH β x i (expectation β k (H β x i))

def Window.raw (W : Window ι) (A : Site N → Field N → ℂ) (x : Site N) :=
  weigh W.mass (fun j => A (x + clockStep N (2*W.offset j)))

lemma weigh_mul (c : ι → ℝ) (z : ℂ) (A : ι → Field N → ℂ) :
    weigh c (fun t U => z * A t U) = fun U => z * weigh c A U := by
  funext U
  simp only [weigh,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

namespace Window
variable (W : Window ι)
theorem raw_current (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :
    normRP β k (W.smear (pathC a β k x i) 0) =
      ‖unitCurrent a β k‖ * normRP β k (W.raw (fun y => rawC β k y i) x) := by
  rw [← normRP_mul]
  unfold smear raw
  rw [← weigh_mul]
  simp only [pathC,zero_add,rawC]
  rfl

theorem raw_error (a β : ℝ) (l : k ≠ 0) (x : Site N) (i : Axis) :
    normRP β k (W.smear (pathR a β k x i) 0) =
      ‖unitCurrent a β k‖ * normRP β k (W.raw (fun y => errorAt β k y i) x) := by
  rw [← norm_neg (unitCurrent a β k),← normRP_mul]
  unfold smear raw
  rw [← weigh_mul]
  apply congrArg (normRP β k)
  apply congrArg (weigh W.mass)
  funext j U
  rw [zero_add]
  exact residual_eq l _ _ _ _ _

end Window

end YMCS.Marked.XJ.Match
end

/-! ## Scale -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

def fee (k : ℤ) (g : ℝ) := ‖(4:ℂ) / (g * anomaly k)‖

lemma norm_unit {a : ℝ} (t : 0 < a) (k : ℤ) (g : ℝ) :
    ‖unitCurrent a (beta g a) k‖ = fee k g / a^4 := by
  rw [physical_units,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg t.le]
  rfl

namespace Window
variable {ι : Type} [Fintype ι] (W : Window ι)

def cost (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  normRP β k (W.raw (fun y => rawC β k y i) x)
def defect (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  normRP β k (W.raw (fun y => errorAt β k y i) x)

theorem current_bound (e : Cut N r) (b : 0 ≤ β) (k : ℤ) (i : Axis)
    (h : LinkRP.margin r (d+2) x) (f : W.fits d) (a : ℝ) :
    budget a β k x i ≤ ‖unitCurrent a β k‖ * W.cost β k x i := by
  have g := W.dominate b k (safeC e a β k i (room_of_margin e h)) f
  rw [W.raw_current] at g
  simpa only [budget,pathC,clock_zero,add_zero,cost] using g

theorem error_bound (e : Cut N r) (b : 0 ≤ β) (l : k ≠ 0) (i : Axis)
    (h : LinkRP.margin r (d+2) x) (f : W.fits d) (a : ℝ) :
    discrepancy a β k x i ≤ ‖unitCurrent a β k‖ * W.defect β k x i := by
  have g := W.dominate b k (safeR e a β k i (room_of_margin e h)) f
  rw [W.raw_error _ _ l] at g
  simp only [pathR,Path.sub,pathC,pathQ,clock_zero,add_zero] at g
  exact g

end Window

end YMCS.Marked.XJ.Match
end

/-! ## Field -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- A translated insertion whose time reflection equals its conjugate.
The support condition includes the two-link collar used by the Wilson force. -/
structure Mark (N : Shape) where
  field : Site N → Field N → ℂ
  cont : ∀ x, Continuous (field x)
  shift : ∀ x v U, field x (slide v U) = field (x+v) U
  reflect : ∀ x U, conj (field x (reflectField U)) = field (reflectSite x) U
  early : ∀ {r} (e : Cut N r) x, LinkRP.margin r 2 x → Early e (field x)

namespace Mark
variable (A : Mark N)

def orbit (x : Site N) : Path N where
  atTime t := A.field (x + clockStep N t)
  cont _ := A.cont _
  cov t s U := by rw [A.shift,clock_add,add_assoc]

def column (β : ℝ) (k : ℤ) (x : Site N) := (innerRP β k (A.field x) (A.field x)).re

lemma pair_at (β : ℝ) (k : ℤ) (x v : Site N) :
    A.column β k x = (pairRead β k (A.field (x+v)) (A.field (reflectSite x+v))).re := by
  simp only [column,innerRP,A.reflect,pairRead]
  have z : Continuous (fun U => A.field x U * A.field (reflectSite x) U) :=
    (A.cont x).mul (A.cont (reflectSite x))
  rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ z]
  simp only [A.shift]

lemma lag (x : Site N) :
    x - reflectSite x = Pi.single 2 (2*x 2+1) := by
  funext i
  by_cases h : i = 2
  · subst i
    rw [Pi.sub_apply,Pi.single_eq_same]
    simp only [reflectSite,rev,Half.mirror,if_true]
    ring
  rw [Pi.sub_apply,Pi.single_eq_of_ne h]
  simp only [reflectSite,rev,Half.mirror,h,if_false]
  abel

lemma coincide (β : ℝ) (k : ℤ) (h : x 2 = y 2) :
    A.column β k x = A.column β k y := by
  have g : x - reflectSite x = y - reflectSite y := by rw [lag,lag,h]
  have z : reflectSite x+(y-x) = reflectSite y := by
    rw [show reflectSite x+(y-x)=y-(x-reflectSite x) by abel,g]
    abel
  rw [A.pair_at β k x (y-x), A.pair_at β k y 0,z]
  simp only [add_zero,add_sub_cancel]

end Mark

end YMCS.Marked.XJ.Match
end

/-! ## Edges -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

namespace Mark
variable (A : Mark N)

lemma symmetric (β : ℝ) (k : ℤ) (x y : Site N) (h : x-reflectSite x = -(y-reflectSite y)) :
    A.column β k x = A.column β k y := by
  have z : reflectSite x+(reflectSite y-x) = y := by
    rw [show reflectSite x+(reflectSite y-x)=reflectSite y-(x-reflectSite x) by abel,h]
    abel
  rw [A.pair_at β k x (reflectSite y-x), A.pair_at β k y 0,z]
  simp only [add_zero,add_sub_cancel,pairRead,mul_comm]

def timeSquare (β : ℝ) (k : ℤ) (t : ℤ) := A.column β k (clockStep N t)

lemma ends (e : Cut N r) (β : ℝ) (k : ℤ) (u : ℤ) :
    A.timeSquare β k u = A.timeSquare β k (r-u) := by
  apply A.symmetric
  rw [lag,lag]
  have h : (2*(clockStep N u 2)+1) + (2*(clockStep N (r-u) 2)+1) = 0 := by
    rw [clockStep,clockStep,Pi.single_eq_same,Pi.single_eq_same,Int.cast_sub,Int.cast_natCast]
    have s := ZMod.natCast_self (N 2).val
    have v : ((↑r:ZMod (N 2).val)+1+r+1) = 0 := by
      rw [← Nat.cast_one,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,← e]
      exact s
    linear_combination v
  apply eq_neg_of_add_eq_zero_left
  rw [← Pi.single_add,h,Pi.single_zero]

lemma clock_room (e : Cut N r) {t : ℤ} (a : 2 ≤ t) (b : t+2 < r) :
    LinkRP.margin r 2 (clockStep N t) := by
  unfold Cut at e
  have d := SplitGeometry.cast_shift (0 : Site N) (u:=t)
    (by simp; omega) (by simp; omega)
  simp only [zero_add,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero] at d
  unfold LinkRP.margin
  omega

theorem bend (e : Cut N r) (b : 0 ≤ β) (k : ℤ) :
    Bend (A.timeSquare β k) 2 (r-3) := by
  intro t p q
  have a (s : ℤ) (h : 2 ≤ s) (d : s+2 < r) :
      Early e ((A.orbit 0).atTime s) := by
    simp only [orbit,zero_add]
    exact A.early e _ (clock_room e h d)
  have v := (A.orbit 0).convex b k (t+1) 1
    (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
  simp only [Path.valAt,orbit,zero_add,show t+1-1=t by omega,
    show t+1+1=t+2 by omega] at v
  exact v

/-- An entire inner time slab and all spatial sites require just one
equal-space reading at the edge of that slab. -/
theorem uniform (e : Cut N r) (b : 0 ≤ β) (k : ℤ)
    (p : 3 ≤ d) (h : LinkRP.margin r d x) :
    normRP β k (A.field x) ≤ normRP β k (A.field (clockStep N d)) := by
  unfold LinkRP.margin at h
  have g := (A.bend e b k).edges (u:=(d:ℤ)) (v:=((x 2).val:ℤ)) (d:=(r:ℤ)-d)
    (by omega) (by omega) (by omega) (by omega)
  rw [← A.ends e β k] at g
  have y : x 2 = clockStep N ((x 2).val) 2 := by
    rw [clockStep,Pi.single_eq_same,Int.cast_natCast,ZMod.natCast_zmod_val]
  apply Real.sqrt_le_sqrt
  change A.column _ _ _ ≤ _
  rw [A.coincide β k y]
  exact g.elim id id

end Mark

end YMCS.Marked.XJ.Match
end

/-! ## Marks -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

def markC (N : Shape) (a β : ℝ) (k : ℤ) (p : i ≠ 2) : Mark N where
  field x := current a β k x i
  cont _ := continuous_const.mul ((H_cont ..).sub continuous_const)
  shift x v U := shifted_current v _ _ _ x _ U
  reflect x U := current_star p a β k x U
  early e _ h := current_early e a β k i h

def markQ (N : Shape) (a β : ℝ) (k : ℤ) (i : Axis) : Mark N where
  field x := natural a β k x i
  cont _ := ((Y_continuous ..).sub continuous_const).div_const _
  shift x v U := local_slide v _ _ _ _ x U
  reflect x U := natural_star a β k x i U
  early e _ h := natural_early e a β k i h

def Mark.sub (A B : Mark N) : Mark N where
  field x U := A.field x U - B.field x U
  cont x := (A.cont x).sub (B.cont x)
  shift x v U := by rw [A.shift,B.shift]
  reflect x U := by rw [map_sub,A.reflect,B.reflect]
  early e x h := (A.early e x h).sub (B.early e x h)

def markR (N : Shape) (a β : ℝ) (k : ℤ) (p : i ≠ 2) :=
  (markQ N a β k i).sub (markC N a β k p)

lemma uniform_current (e : Cut N r) (b : 0 ≤ β) (a : ℝ) (k : ℤ)
    (p : 3 ≤ d) (h : LinkRP.margin r d x) (v : i ≠ 2) :
    budget a β k x i ≤ budget a β k (clockStep N d) i :=
  (markC N a β k v).uniform e b k p h

lemma uniform_error (e : Cut N r) (b : 0 ≤ β) (a : ℝ) (k : ℤ)
    (p : 3 ≤ d) (h : LinkRP.margin r d x) (v : i ≠ 2) :
    discrepancy a β k x i ≤ discrepancy a β k (clockStep N d) i :=
  (markR N a β k v).uniform e b k p h

lemma edge_room (e : Cut N r) (f : 2*d < r) (p : m+2 ≤ d) :
    LinkRP.margin r (m+2) (clockStep N d) := by
  have z : (clockStep N d 2).val = d := by
    rw [clockStep,Pi.single_eq_same,Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by unfold Cut at e;omega)
  unfold LinkRP.margin
  rw [z]; omega

end YMCS.Marked.XJ.Match
end

/-! ## Slab -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {ι : Type} [Fintype ι] {W : Window ι}

/-- Two unscaled positive measurements per spatial direction. The same
physical spacing is used for the entire slab. -/
structure Test (N : Shape) (a β : ℝ) (k : ℤ) (W : Window ι) (d : ℕ) (D E : ℝ) : Prop where
  control : ∀ i : Axis, i ≠ 2 → W.cost β k (clockStep N d) i ≤ D*a^4
  mismatch : ∀ i : Axis, i ≠ 2 → W.defect β k (clockStep N d) i ≤ E*a^4

structure Slab (N : Shape) (W : Window ι) (r d : ℕ) : Prop where
  cut : Cut N r
  guard : 3 ≤ d
  size : 2*d < r
  fits : W.fits (↑(d-2:ℕ))

lemma scale (g : ℝ) (t : 0 < a) {y : ℝ} (k : ℤ)
    (h : y ≤ D*a^4) : ‖unitCurrent a (beta g a) k‖ * y ≤ fee k g * D := by
  rw [norm_unit t,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < a^4)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

variable {g : ℝ}

lemma Test.bounds (b : 0 ≤ beta g a) (t : 0 < a) (l : k ≠ 0)
    (s : Slab N W r d) (z : Test N a (beta g a) k W d D E)
    (h : LinkRP.margin r d x) (v : i ≠ 2) :
    budget a (beta g a) k x i ≤ fee k g * D ∧
    discrepancy a (beta g a) k x i ≤ fee k g * E := by
  have p := s.guard
  have m := edge_room s.cut s.size (show d-2+2 ≤ d by omega)
  exact ⟨(uniform_current s.cut b a k p h v).trans
       ((W.current_bound s.cut b k i m s.fits a).trans (scale g t k (z.control i v))),
    (uniform_error s.cut b a k p h v).trans
       ((W.error_bound s.cut b l i m s.fits a).trans (scale g t k (z.mismatch i v)))⟩

theorem Test.slab (b : 0 ≤ beta g a) (t : 0 < a) (l : k ≠ 0)
    (s : Slab N W r d) (z : Test N a (beta g a) k W d D E)
    (hx : LinkRP.margin r d x) (hy : LinkRP.margin r d y) (p : i ≠ 2) (q : j ≠ 2) :
    ‖pairRead (beta g a) k (natural a (beta g a) k x i)
      (natural a (beta g a) k (reflectSite y) j) -
      pairRead (beta g a) k (current a (beta g a) k x i)
      (current a (beta g a) k (reflectSite y) j)‖ ≤ fee k g ^ 2 * (2*D*E + E^2) := by
  obtain ⟨v,f⟩ := z.bounds b t l s hx p
  obtain ⟨w,u⟩ := z.bounds b t l s hy q
  have hd := s.guard
  have x₀ : LinkRP.margin r 2 x := by unfold LinkRP.margin at *; omega
  have y₀ : LinkRP.margin r 2 y := by unfold LinkRP.margin at *; omega
  exact (physical_compare s.cut b a k q x₀ y₀ v w f u).trans_eq (by ring)

end YMCS.Marked.XJ.Match
end

/-! ## Position -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- The two physical insertions can be shifted together to opposite
halves of the torus. No restrictions are imposed on their spatial sites. -/
def Apart (r d : ℕ) (x y : Site N) :=
  2*d+1 ≤ (x 2-y 2).val ∧ (x 2-y 2).val + (2*d+1) ≤ 2*r

lemma time_read (x : Site N) : reflectSite x 2 = -x 2 - 1 := by
  simp [reflectSite,rev,Half.mirror]

lemma place (e : Cut N r) (h : Apart r d x y) :
    ∃ v : Site N, LinkRP.margin r d (x+v) ∧ LinkRP.margin r d (reflectSite (y+v)) := by
  let s := (x 2-y 2).val
  let p := (s-1)/2
  let q := s-1-p
  have h₁ : 2*d+1 ≤ s := h.1
  have h₂ : s+(2*d+1) ≤ 2*r := h.2
  have t : s = p+q+1 := by dsimp [p,q]; omega
  have lp : d ≤ p ∧ p+d < r := by dsimp [p];omega
  have lq : d ≤ q ∧ q+d < r := by dsimp [q,p];omega
  let v : Site N := Pi.single 2 ((p:ZMod (N 2).val)-x 2)
  have a : (x+v) 2 = ↑p := by
    simp only [Pi.add_apply,v,Pi.single_eq_same,add_sub_cancel]
  have b : reflectSite (y+v) 2 = ↑q := by
    have g : (s:ZMod (N 2).val) = x 2-y 2 := ZMod.natCast_zmod_val _
    rw [t,Nat.cast_add,Nat.cast_add,Nat.cast_one] at g
    rw [time_read,Pi.add_apply]
    change -(y 2 + ((p:ZMod (N 2).val) - x 2)) - 1 = ↑q
    rw [show -(y 2 + ((p:ZMod (N 2).val) - x 2)) - 1 = (x 2-y 2)-p-1 by abel,← g]
    abel
  refine ⟨v,?_,?_⟩
  · unfold LinkRP.margin
    rw [a,ZMod.val_natCast_of_lt (by unfold Cut at e;omega)]
    exact lp
  unfold LinkRP.margin
  rw [b,ZMod.val_natCast_of_lt (by unfold Cut at e;omega)]
  exact lq

lemma move_pair (A B : Mark N) (β : ℝ) (k : ℤ) (x y v : Site N) :
    pairRead β k (A.field x) (B.field y) =
    innerRP β k (A.field (x+v)) (B.field (reflectSite (y+v))) := by
  have h : Continuous (fun U => A.field x U * B.field y U) := (A.cont x).mul (B.cont y)
  unfold pairRead innerRP
  rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ h]
  simp only [A.shift,B.shift,B.reflect,SplitGeometry.reflect_twice]

end YMCS.Marked.XJ.Match
end

/-! ## Arbitrary -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {ι : Type} [Fintype ι] {W : Window ι} {g : ℝ}

/-- The second point need not be the mirror of the first. The error is
uniform in both spatial sites, the time separation, and the two labels. -/
theorem Test.arbitrary (b : 0 ≤ beta g a) (t : 0 < a) (l : k ≠ 0)
    (s : Slab N W r d) (z : Test N a (beta g a) k W d D E)
    (h : Apart r d x y) (p : i ≠ 2) (q : j ≠ 2) :
    ‖pairRead (beta g a) k (natural a (beta g a) k x i) (natural a (beta g a) k y j) -
      pairRead (beta g a) k (current a (beta g a) k x i) (current a (beta g a) k y j)‖ ≤
      fee k g ^ 2 * (2*D*E + E^2) := by
  obtain ⟨v,hx,hy⟩ := place s.cut h
  have f := move_pair (markQ N a (beta g a) k i) (markQ N a (beta g a) k j) (beta g a) k x y v
  have w := move_pair (markC N a (beta g a) k p) (markC N a (beta g a) k q) (beta g a) k x y v
  simp only [markQ,natural_pair] at f
  simp only [markC,current_pair q] at w
  rw [f,w]
  exact z.slab b t l s hx hy p q

theorem one_side (b : 0 ≤ β) (k : ℤ) {P : Field N → ℂ}
    (f : Early e F) (g : Early e G) (p : Early e P) :
    ‖innerRP β k F G - innerRP β k P G‖ ≤
    normRP β k (fun U => F U-P U) * normRP β k G := by
  rw [← inner_sub_left β k f.1 p.1 g.1]
  exact rp_schwarz b k (f.sub p) g

lemma norm_sum (b : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) :
    normRP β k F ≤ normRP β k G + normRP β k (fun U => F U-G U) := by
  have c := (Complex.re_le_norm _).trans (rp_schwarz b k g f)
  have d := (Complex.re_le_norm _).trans (rp_schwarz b k (f.sub g) f)
  rw [inner_sub_left β k f.1 g.1 f.1,Complex.sub_re,← f.square b k] at d
  rcases (Real.sqrt_nonneg (innerRP β k F F).re).eq_or_lt with j|j
  · change 0 = normRP β k F at j
    rw [← j]; exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < normRP β k F from j)
  linarith only [c,d]

end YMCS.Marked.XJ.Match
end

/-! ## Criterion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {ι : Type} [Fintype ι] {W : Window ι} {g : ℝ}

theorem Test.one (b : 0 ≤ beta g a) (t : 0 < a) (l : k ≠ 0)
    (s : Slab N W r d) (z : Test N a (beta g a) k W d D E)
    (h : Apart r d x y) (p : i ≠ 2) (q : j ≠ 2) :
    ‖pairRead (beta g a) k (current a (beta g a) k x i) (natural a (beta g a) k y j) -
      pairRead (beta g a) k (natural a (beta g a) k x i) (natural a (beta g a) k y j)‖ ≤
      fee k g ^ 2 * E * (D + E) := by
  obtain ⟨v,hx,hy⟩ := place s.cut h
  obtain ⟨_,m⟩ := z.bounds b t l s hx p
  obtain ⟨w,n⟩ := z.bounds b t l s hy q
  have hd := s.guard
  have u : LinkRP.margin r 2 (x+v) := by unfold LinkRP.margin at *; omega
  have o : LinkRP.margin r 2 (reflectSite (y+v)) := by unfold LinkRP.margin at *; omega
  have f := move_pair (markQ N a (beta g a) k i) (markQ N a (beta g a) k j) (beta g a) k x y v
  have c := move_pair (markC N a (beta g a) k p) (markQ N a (beta g a) k j) (beta g a) k x y v
  simp only [markQ,markC] at f c
  rw [norm_sub_rev,f,c]
  have ay := natural_early s.cut a (beta g a) k j o
  have cy := current_early s.cut a (beta g a) k j o
  apply (one_side b k (natural_early s.cut a _ k i u) ay (current_early s.cut a _ k i u)).trans
  have M : 0 ≤ fee k g * E := le_trans (Real.sqrt_nonneg _) m
  apply (mul_le_mul m ((norm_sum b k ay cy).trans (add_le_add w n)) (Real.sqrt_nonneg _) M).trans_eq
  ring

lemma fee_pos (l : k ≠ 0) (p : 0 < g) : 0 < fee k g :=
  norm_pos_iff.mpr (div_ne_zero (by norm_num) (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr p.ne') (nz_anomaly l)))

/-- The desired signed error at a point, including the full seventh power
of the lattice spacing, from two positive measurements at one time. -/
theorem Test.seventh (b : 0 ≤ beta g a) (t : 0 < a) (l : k ≠ 0) (c : 0 < g)
    (s : Slab N W r d) (z : Test N a (beta g a) k W d D E)
    (h : Apart r d x y) (p : i ≠ 2) (q : j ≠ 2) :
    ‖pairRead (beta g a) k (errorAt (beta g a) k x i)
      (fluctY (beta g a) k y (Cyclic.diag j))‖ ≤
      a^7 * (fee k g * E * (D + E)) := by
  have m := z.one b t l s h p q
  have w := one_residual l g a x y i (Cyclic.diag j)
  unfold natural at m w
  rw [w, norm_mul,norm_div _ ((a:ℂ)^7),norm_pow,Complex.norm_real,Real.norm_of_nonneg t.le] at m
  apply le_of_mul_le_mul_left _ (fee_pos l c)
  rw [← mul_div_assoc] at m
  exact ((div_le_iff₀ (by positivity : 0 < a^7)).mp m).trans_eq (by unfold fee;ring)

end YMCS.Marked.XJ.Match
end

/-! ## Project -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

def center (β : ℝ) (k : ℤ) (F : Field N → ℂ) (U : Field N) :=
  F U - expectation β k F

lemma early_center (β : ℝ) (k : ℤ) (f : Early e F) : Early e (center β k F) :=
  f.sub ⟨continuous_const,fun _ => rfl⟩

lemma normalized (b : 0 ≤ β) (k : ℤ) (z : ℂ) :
    expectation β k (fun _ : Field N => z) = z := by
  have t : expectation β k (fun _ : Field N => 1) = 1 := empty_average b k N
  simpa only [t,mul_one] using expect_factor β k (fun _ : Field N => 1) z

lemma mean_zero (b : 0 ≤ β) (k : ℤ) (f : Continuous F) :
    expectation β k (center β k F) = 0 := by
  unfold center
  rw [← lin_sub β k f continuous_const,normalized b,sub_self]

lemma center_orth (b : 0 ≤ β) (k : ℤ) (f : Continuous F) (z : ℂ) :
    innerRP β k (center β k F) (fun _ => z) = 0 := by
  unfold innerRP
  simp only [mul_comm _ (conj z)]
  rw [expect_factor,mean_zero b k f,mul_zero]

/-- Subtracting the measured mean cannot increase the reflected seminorm,
even for a complex signed expectation. -/
lemma contract_center (b : 0 ≤ β) (k : ℤ) (f : Early e F) :
    normRP β k (center β k F) ≤ normRP β k F := by
  have z := early_center β k f
  have d : innerRP β k (center β k F) (center β k F) =
      innerRP β k (center β k F) F := by
    change innerRP β k (center β k F) (fun U => F U - expectation β k F) = _
    rw [inner_sub_right β k f.1 continuous_const z.1,center_orth b k f.1,sub_zero]
  have w := (Complex.re_le_norm _).trans (rp_schwarz b k z f)
  rw [← d,← z.square b k,pow_two] at w
  by_cases h : 0 < normRP β k (center β k F)
  · exact le_of_mul_le_mul_left w h
  exact (not_lt.mp h).trans (Real.sqrt_nonneg _)

end YMCS.Marked.XJ.Match
end

/-! ## Budget -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

open Shell.MarkFlow
def Pairs (N : Shape) (β : ℝ) (k : ℤ) (B : ℝ) :=
  ∀ (x y : Site N) (p q : XJ.Probe),
    ‖pairRead β k (XJ.raw β x p) (XJ.raw β y q)‖ ≤ B

variable {B : ℝ}

theorem pair_budget (k : ℤ) (h : L ∈ sizes) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      Pairs w.sides (beta 1 w.a) k B := by
  obtain ⟨B,t⟩ := raw_uniform k h 2
  refine ⟨|B|,abs_nonneg _,?_⟩
  filter_upwards [t] with w z x y p q
  have a := z ![x,y] ![p,q]
  simpa [Fin.prod_univ_two,pairRead] using a.trans (le_abs_self B)

lemma reflected_h_sq (i₂ : i ≠ 2) (β : ℝ) (k : ℤ) (x : Site N) :
    ‖innerRP β k (H β x i) (H β x i)‖ =
    ‖pairRead β k (XJ.raw β x (.inr i)) (XJ.raw β (reflectSite x) (.inr i))‖ := by
  simp only [innerRP,reflected_H i₂,map_neg,real_H,mul_neg,pairRead,raw_h]
  have h : expectation β k (fun U => -(H β x i U * H β (reflectSite x) i U)) =
      -(expectation β k (fun U => H β x i U * H β (reflectSite x) i U)) := by
    simpa only [neg_one_mul] using expect_factor β k (fun U => H β x i U * H β (reflectSite x) i U) (-1)
  rw [h,norm_neg]

def bladeY (β : ℝ) (x : Site N) (i : Axis) (U : Field N) := Y β U x (Cyclic.diag i)

lemma reflected_y_sq (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :
    innerRP β k (bladeY β x i) (bladeY β x i) =
    pairRead β k (XJ.raw β x (.inl (Cyclic.diag i)))
      (XJ.raw β (reflectSite x) (.inl (Cyclic.diag i))) := by
  have p : parity 2 (Cyclic.diag i) = 1 := if_pos Iff.rfl
  have z (U : Field N) (y : Site N) (p : Label) : conj (Y β U y p) = Y β U y p := Y_real ..
  simp only [innerRP,bladeY,reflectField,Y_mirror,Y_rev,p,one_mul,z,pairRead,raw_y]
  rfl

lemma Pairs.hNorm (t : Pairs N β k B) (x : Site N) (p : i ≠ 2) :
    normRP β k (H β x i) ≤ Real.sqrt B := by
  apply Real.sqrt_le_sqrt
  apply (Complex.re_le_norm _).trans
  rw [reflected_h_sq p]
  exact t _ _ _ _

lemma Pairs.yNorm (t : Pairs N β k B) (x : Site N) (i : Axis) :
    normRP β k (bladeY β x i) ≤ Real.sqrt B := by
  apply Real.sqrt_le_sqrt
  rw [reflected_y_sq]
  exact (Complex.re_le_norm _).trans (t _ _ _ _)

end YMCS.Marked.XJ.Match
end

/-! ## Ceiling -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {B : ℝ}

lemma early_blade (e : Cut N r) (β : ℝ) (i : Axis) (h : LinkRP.margin r 2 x) :
    Early e (bladeY β x i) := by
  exact ⟨Y_continuous _ _ _,fun U => by simp only [bladeY,Y,clover,leaf_same e U h]⟩

lemma norm_natural (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :
    normRP β k (natural a β k x i) =
    ‖(1:ℂ) / (a:ℂ)^3‖ * normRP β k (center β k (bladeY β x i)) := by
  rw [← normRP_mul]
  apply congrArg (normRP β k)
  funext U
  unfold center bladeY natural localQ target
  ring

lemma Pairs.natural_bound (e : Cut N r) (b : 0 ≤ β) (t : Pairs N β k B)
    (h : LinkRP.margin r 2 x) (i : Axis) (v : 0 < a) (u : a ≤ 1) :
    normRP β k (natural a β k x i) ≤ Real.sqrt B / a^4 := by
  rw [norm_natural,norm_div,norm_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg v.le]
  have m := (contract_center b k (early_blade e β i h)).trans (t.yNorm x i)
  rw [one_div,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right m (by positivity : 0 ≤ a^3)).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (pow_le_pow_of_le_one v.le u (by decide)))

lemma Pairs.current_bound (e : Cut N r) (b : 0 ≤ beta 1 a) (t : Pairs N (beta 1 a) k B)
    (h : LinkRP.margin r 2 x) (p : i ≠ 2) (v : 0 < a) :
    budget a (beta 1 a) k x i ≤ (fee k 1 * Real.sqrt B) / a^4 := by
  have m := (contract_center b k (H_early e _ i h)).trans (t.hNorm x p)
  unfold budget
  change normRP _ _ (fun U => unitCurrent a (beta 1 a) k * center (beta 1 a) k (H _ x i) U) ≤ _
  rw [normRP_mul,norm_unit v,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m (norm_nonneg _)) (by positivity)

lemma norm_difference (b : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) :
    normRP β k (fun U => F U-G U) ≤ normRP β k F + normRP β k G := by
  have h := norm_sum b k (f.sub g) f
  have c : (fun U => F U-G U-F U) = (fun U => (-1:ℂ) * G U) := by funext U;ring
  rw [c,normRP_mul,norm_neg,norm_one,one_mul] at h
  exact h

end YMCS.Marked.XJ.Match
end

/-! ## Channels -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- false = normalized current. true = normalized mismatch. -/
def measured (mismatch : Bool) (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  if mismatch then residual a β k x i else current a β k x i

def stream (mismatch : Bool) (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) : Path N :=
  if mismatch then pathR a β k x i else pathC a β k x i

lemma stream_at (c : Bool) (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : ℤ) :
    (stream c a β k x i).atTime s = measured c a β k (x + clockStep N s) i := by
  cases c <;> rfl

lemma measured_early (e : Cut N r) (a β : ℝ) (k : ℤ) (c : Bool) (i : Axis)
    (h : LinkRP.margin r 2 x) : Early e (measured c a β k x i) := by
  cases c
  · exact current_early e a β k i h
  exact (natural_early e a β k i h).sub (current_early e a β k i h)

def cap (k : ℤ) (B : ℝ) := Real.sqrt B + fee k 1 * Real.sqrt B
lemma cap_nonneg (k : ℤ) (B : ℝ) : 0 ≤ cap k B := by unfold cap fee; positivity

theorem measured_bounded {B : ℝ} (e : Cut N r) (b : 0 ≤ beta 1 a)
    (t : Pairs N (beta 1 a) k B) (v : 0 < a) (u : a ≤ 1)
    (p : i ≠ 2) (c : Bool) (h : LinkRP.margin r 2 x) :
    normRP (beta 1 a) k (measured c a (beta 1 a) k x i) ≤ cap k B / a^4 := by
  have w := t.current_bound e b h p v
  unfold cap
  rw [add_div]
  cases c
  · exact w.trans (le_add_of_nonneg_left (by positivity))
  exact (norm_difference b k (natural_early e a _ k i h) (current_early e a _ k i h)).trans
    (add_le_add (t.natural_bound e b h i v u) w)

lemma measured_panel (e : (N 2).val = Plane.gap r 0) (a β : ℝ) (k : ℤ) (i : Axis)
    (c : Bool) (h : LinkRP.margin r 2 x) (U : Field N) :
    measured c a β k x i (LinkRP.fill ((panel e).near U)) = measured c a β k x i U := by
  have z (j : Axis) (w : Corners) :
      blades (LinkRP.fill ((panel e).near U)) x j w = blades U x j w :=
    panel_leaf_same e U h _ _ _ _
  cases c <;> simp only [measured, Bool.false_eq_true, if_false,if_true,residual,natural,
    localQ,Y,clover,panel_leaf_same e U h,current,centeredH,H,force_dep z]

end YMCS.Marked.XJ.Match
end

/-! ## Strip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

lemma panel_cut (e : (N 2).val = Plane.gap r 0) : Cut N (r+1) := e

lemma room_weaken {s t : ℤ} (h : Room r x s t) :
    Room (r+1) x s t :=
  fun j u v => ⟨(h j u v).1, Nat.lt_succ_of_lt (h j u v).2⟩

theorem walking (e : (N 2).val = Plane.gap r 0) (c : Bool) (a β : ℝ) (k : ℤ) (i : Axis)
    {s t : ℤ} (h : Room r x s t) : Walk e (stream c a β k x i).line s t := by
  constructor
  · intro j u v
    refine ⟨(stream ..).cont _,(stream c a β k x i).line.cb _,?_,fun _ => rfl⟩
    change ∀ U, (stream c a β k x i).atTime j _ = _
    simp only [Path.line,stream_at]
    exact (measured_early (panel_cut e) a β k c i (room_weaken h j u v)).2
  · intro j u v U
    change (stream c a β k x i).atTime j _ = _
    simp only [Path.line,stream_at,measured_panel e a β k i c (h j u v)]
  · intro j U
    exact (stream ..).cov j 1 U

lemma stream_square (c : Bool) (a β : ℝ) (k : ℤ) (i : Axis) (x : Site N)
    (l : ℤ) (j : ℕ) :
    (lineValue (stream c a β k x i).line β k l (2*j)).re =
    (stream c a β k x i).valAt β k (l+j) := by
  let A := stream c a β k x i
  rw [two_mul,← sum_index (A.hankel β k)]
  rfl

lemma padded (e : (N 2).val = Plane.gap r 0) (h : LinkRP.margin r (d+3) x) :
    Room r x 0 (↑d+1) := by
  intro j u v
  unfold Plane.gap Plane.panelWidth at e
  unfold LinkRP.margin at *
  have t := SplitGeometry.cast_shift x (u:=j) (by omega) (by omega)
  omega

end YMCS.Marked.XJ.Match
end

/-! ## List -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- A moment certificate on both sides of the desired time. End readings
are allowed to grow like the eighth inverse power of spacing. -/
structure Recorded (A : Path N) (β : ℝ) (k : ℤ) (d : ℕ) (M : ℝ)
    (S : ListSpectrum) : Prop where
  matchAt : ∀ m : ℕ, m ≤ 2*d →
    lineValue A.line β k (-↑d) (2*m) = (moment S (2*m) : ℂ)
  left : moment S 0 ≤ M
  right : moment S (2*(2*d)) ≤ M

lemma square_cost {B : ℝ} (e : (N 2).val = Plane.gap r 0)
    (b : 0 ≤ beta 1 a) (t : Pairs N (beta 1 a) k B) (v : 0 < a) (u : a ≤ 1)
    (p : i ≠ 2) (c : Bool) (h : LinkRP.margin r (d+3) x)
    (m : ℕ) (q : m ≤ 2*d) :
    (stream c a (beta 1 a) k x i).valAt (beta 1 a) k (-(d:ℤ)+m) ≤ (cap k B/a^4)^2 := by
  have f := room_weaken (padded e h) (-(d:ℤ)+m) (by omega) (by omega)
  have z := measured_early (panel_cut e) a (beta 1 a) k c i f
  rw [Path.valAt,stream_at,← z.square b k]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (measured_bounded (panel_cut e) b t v u p c f) _

theorem record {B : ℝ} (e : (N 2).val = Plane.gap r 0)
    (b : 0 ≤ beta 1 a) (t : Pairs N (beta 1 a) k B) (v : 0 < a) (u : a ≤ 1)
    (p : i ≠ 2) (c : Bool) (h : LinkRP.margin r (d+3) x) :
    ∃ S, Recorded (stream c a (beta 1 a) k x i) (beta 1 a) k d ((cap k B/a^4)^2) S := by
  let A := stream c a (beta 1 a) k x i
  obtain ⟨S,f⟩ := strip_spectrum (n:=2*d) (l:=-(d:ℤ)) b (A.hankel _ k)
    (walking e c a _ k i (padded e h)) (by omega) (by omega)
  have g (m : ℕ) (q : m ≤ 2*d) : moment S (2*m) ≤ (cap k B/a^4)^2 := by
    have y := congrArg Complex.re (f (2*m) (by omega))
    rw [Complex.ofReal_re] at y
    rw [← y]
    unfold A
    rw [stream_square]
    exact square_cost e b t v u p c h m q
  exact ⟨S,fun m w => f _ (by omega),g 0 (by omega),g _ le_rfl⟩

end YMCS.Marked.XJ.Match
end

/-! ## Tail -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- Keep only modes whose change over the whole half-interval is at most
a factor of 1/ε in either direction. -/
def retained (ε : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ε ≤ x^n ∧ ε * x^n ≤ 1

def bandMass (S : ListSpectrum) (n : ℕ) (ε : ℝ) :=
  ∑ i, if retained ε n (S.mode i) then S.weight i * S.mode i ^ n else 0

lemma band_nonneg (S : ListSpectrum) (n : ℕ) (ε : ℝ) : 0 ≤ bandMass S n ε := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (S.charge i) (pow_nonneg (S.positive i) _)
  exact le_rfl

lemma tail_point {w x ε : ℝ} (p : 0 ≤ w) (q : 0 ≤ x) (t : 0 ≤ ε) (n : ℕ) :
    0 ≤ w*x^n - (if retained ε n x then w*x^n else 0) ∧
    w*x^n - (if retained ε n x then w*x^n else 0) ≤ ε * (w*x^0+w*x^(2*n)) := by
  split
  · rw [sub_self]
    exact ⟨le_rfl,by positivity⟩
  rename_i h
  rw [sub_zero,pow_zero,mul_one,two_mul,pow_add]
  refine ⟨by positivity,?_⟩
  by_cases g : ε ≤ x^n
  · have v : 1 < ε*x^n := lt_of_not_ge fun z => h ⟨g,z⟩
    have a := mul_le_mul_of_nonneg_left v.le (show 0 ≤ w*x^n by positivity)
    nlinarith only [a,mul_nonneg t p]
  have a := mul_le_mul_of_nonneg_left (not_le.mp g).le p
  nlinarith only [a,mul_nonneg t (show 0 ≤ w*(x^n*x^n) by positivity)]

theorem tail (S : ListSpectrum) (n : ℕ) {ε : ℝ} (t : 0 ≤ ε) :
    0 ≤ moment S n - bandMass S n ε ∧
    moment S n - bandMass S n ε ≤ ε * (moment S 0 + moment S (2*n)) := by
  simp only [CutSpectra.moment,bandMass,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact ⟨Finset.sum_nonneg (fun i _ => (tail_point (S.charge i) (S.positive i) t n).1),
    Finset.sum_le_sum (fun i _ => (tail_point (S.charge i) (S.positive i) t n).2)⟩

end YMCS.Marked.XJ.Match
end

/-! ## Critical -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

variable {S : ListSpectrum} {B : ℝ}

lemma Recorded.mid {A : Path N} (h : Recorded A β k d B S) :
    A.valAt β k 0 = moment S (2*d) := by
  have g := congrArg Complex.re (h.matchAt d (by omega))
  rw [Complex.ofReal_re,two_mul,← sum_index (A.hankel β k),neg_add_cancel] at g
  rw [two_mul]
  exact g

lemma Recorded.drop {A : Path N} {ε : ℝ} (h : Recorded A β k d B S)
    (p : 0 ≤ ε) :
    0 ≤ A.valAt β k 0 - bandMass S (2*d) ε ∧
      A.valAt β k 0 - bandMass S (2*d) ε ≤ ε * (B+B) := by
  rw [h.mid]
  have v := tail S (2*d) p
  exact ⟨v.1,v.2.trans (mul_le_mul_of_nonneg_left (add_le_add h.left h.right) p)⟩

lemma cancel_eight (v : 0 < a) (p : ℕ) (C : ℝ) :
    a^(8+p)*((C/a^4)^2+(C/a^4)^2) = 2*C^2*a^p := by
  rw [pow_add]
  field_simp
  ring

/-- For any requested power of spacing the omitted part is bounded uniformly
for every admissible moment list. The unbounded physical normalization is
already included. -/
theorem slim (e : (N 2).val = Plane.gap r 0) (b : 0 ≤ beta 1 a)
    (v : 0 < a) (c : Bool) (h : LinkRP.margin r (d+3) x)
    (g : Recorded (stream c a (beta 1 a) k x i) (beta 1 a) k d ((cap k B/a^4)^2) S)
    (p : ℕ) :
    0 ≤ normRP (beta 1 a) k (measured c a (beta 1 a) k x i)^2 -
      bandMass S (2*d) (a^(8+p)) ∧
    normRP (beta 1 a) k (measured c a (beta 1 a) k x i)^2 -
      bandMass S (2*d) (a^(8+p)) ≤ 2*(cap k B)^2*a^p := by
  have y := g.drop (show 0 ≤ a^(8+p) by positivity)
  rw [cancel_eight v] at y
  have f := measured_early (panel_cut e) a (beta 1 a) k c i
    (x:=x) (by unfold LinkRP.margin at *;omega)
  rw [f.square b k]
  simpa only [Path.valAt,stream_at,clock_zero,add_zero] using y

end YMCS.Marked.XJ.Match
end

/-! ## Frequency -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- The two-sided condition excludes both a rapidly growing transfer ratio
and a rapidly decaying one. -/
lemma retained.log_bound {a x : ℝ} {p : ℕ} (h : retained (a^p) n x)
    (b : 0 < a) (f : 0 ≤ x) (d : 0 < n) :
    0 < x ∧ (n:ℝ)*|Real.log x| ≤ -(p:ℝ)*Real.log a := by
  have z : 0 < x := by
    by_contra! q
    have u := h.1
    rw [le_antisymm q f,zero_pow d.ne'] at u
    exact (pow_pos b p).not_ge u
  have v := Real.log_le_log (pow_pos b p) h.1
  have u := Real.log_le_log (mul_pos (pow_pos b p) (pow_pos z n)) h.2
  rw [Real.log_mul (pow_pos b p).ne' (pow_pos z n).ne',Real.log_one,
    Real.log_pow,Real.log_pow] at u
  rw [Real.log_pow,Real.log_pow] at v
  refine ⟨z,?_⟩
  rw [show (n:ℝ)*|Real.log x| = |(n:ℝ)*Real.log x| by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem retained.energy {a x ρ : ℝ} {p : ℕ}
    (h : retained (a^p) n x) (v : 0 < a) (f : 0 ≤ x)
    (p₀ : 0 < ρ) (t : ρ ≤ (n:ℝ)*a) :
    0 < x ∧ |Real.log x| / a ≤ -(p:ℝ)*Real.log a / ρ := by
  have d : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at t; linarith
  obtain ⟨z,u⟩ := h.log_bound v f d
  refine ⟨z,(div_le_div_iff₀ v p₀).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm |Real.log x|]
  exact mul_le_mul_of_nonneg_right u v.le

end YMCS.Marked.XJ.Match
end

/-! ## Uniform -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}

/-- On every sufficiently fine lattice near a fixed torus, the high
transfer ratios carry at most an arbitrary power of the spacing after
physical normalization. The same constant works on all the indicated
strips, axes, and for both the current and the residual. -/
theorem near_torus (k : ℤ) (h : L ∈ sizes) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 →
      ∀ x : Site w.sides, LinkRP.margin r (d+3) x →
      ∀ i : Axis, i ≠ 2 → ∀ c : Bool,
        let β := beta 1 w.a
        let A := stream c w.a β k x i
        let M := (cap k B/w.a^4)^2
        (∃ S, Recorded A β k d M S) ∧
        ∀ S, Recorded A β k d M S → ∀ p : ℕ,
          0 ≤ normRP β k (measured c w.a β k x i)^2 - bandMass S (2*d) (w.a^(8+p)) ∧
          normRP β k (measured c w.a β k x i)^2 - bandMass S (2*d) (w.a^(8+p)) ≤
            2*(cap k B)^2*w.a^p := by
  obtain ⟨B,b,f⟩ := pair_budget k h
  refine ⟨B,b,?_⟩
  filter_upwards [f,(spacing L).eventually (gt_mem_nhds zero_lt_one)] with w z u r d e x hx i p c
  exact ⟨record e (beta_pos w).le z w.pos u.le p c hx,
    fun _ g => slim e (beta_pos w).le w.pos c hx g⟩

/-- At a fixed positive physical margin the retained interval has only
logarithmic width in physical units. -/
theorem retained.physical {a ρ x : ℝ} {p : ℕ}
    (h : retained (a^(8+p)) (2*d) x) (v : 0 < a) (f : 0 ≤ x)
    (p₀ : 0 < ρ) (t : ρ ≤ (d:ℝ)*a) :
    0 < x ∧ |Real.log x| / a ≤ -(8+(p:ℝ))*Real.log a / (2*ρ) := by
  have y := h.energy v f (show 0 < 2*ρ by positivity) (by push_cast; linarith)
  push_cast at y
  exact y

end YMCS.Marked.XJ.Match
end

/-! ## Signal -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- A real, time-odd, translation covariant function of the local leaves.
The heat condition at a single site supplies all uniform tail estimates. -/
structure Signal (N : Shape) where
  bare : Site N → Field N → ℂ
  cont : ∀ x, Continuous (bare x)
  shift : ∀ x v U, bare x (slide v U) = bare (x+v) U
  real : ∀ x U, conj (bare x U) = bare x U
  odd : ∀ x U, bare x (reflectField U) = -bare (reflectSite x) U
  dep : ∀ x U V, (∀ j w, blades U x j w = blades V x j w) → bare x U = bare x V
  heat : Wide N → HeatFactor (bare (pivot N))

def reading (β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :=
  (16*(β:ℂ))*i.bare x U

lemma reading_cont (β : ℝ) (x : Site N) (i : Signal N) : Continuous (reading β x i) :=
  continuous_const.mul (i.cont x)

lemma shifted_reading (v : Site N) (β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :
    reading β x i (slide v U) = reading β (x+v) i U := by rw [reading,i.shift];rfl

lemma real_reading (β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :
    conj (reading β x i U) = reading β x i U := by simp only [reading,map_mul,map_ofNat,
      Complex.conj_ofReal,i.real]

lemma reflected_reading (β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :
    reading β x i (reflectField U) = -reading β (reflectSite x) i U := by
  simp only [reading,i.odd,mul_neg]

lemma reading_early (e : Cut N r) (β : ℝ) (i : Signal N) (h : LinkRP.margin r 2 x) :
    Early e (reading β x i) := by
  refine ⟨reading_cont ..,fun U => ?_⟩
  rw [reading,reading,i.dep x _ U (fun _ _ => leaf_same e U h _ _ _ _)]

def AllPairs (N : Shape) (β : ℝ) (k : ℤ) (B : ℝ) :=
  ∀ x y : Site N, ∀ i j : Signal N, ‖pairRead β k (reading β x i) (reading β y j)‖ ≤ B

end YMCS.Marked.XJ.Match
end

/-! ## Odd -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- The factor i makes the time-odd real signal a reflected mark. -/
def oddH (N : Shape) (β : ℝ) (i : Signal N) : Mark N where
  field x U := Complex.I * reading β x i U
  cont x := continuous_const.mul (reading_cont ..)
  shift x v U := by rw [shifted_reading]
  reflect x U := by simp [reflected_reading,real_reading]
  early e x h := ⟨continuous_const.mul (reading_cont ..),fun U =>
    congrArg (Complex.I * ·) ((reading_early e β i h).2 U)⟩

lemma odd_norm (i : Signal N) (β : ℝ) (k : ℤ) (x : Site N) :
    normRP β k ((oddH N β i).field x) = normRP β k (reading β x i) := by
  simp only [oddH,normRP_mul,Complex.norm_I,one_mul]

lemma odd_pair (i : Signal N) (β : ℝ) (k : ℤ) (x y : Site N) :
    pairRead β k ((oddH N β i).field x) ((oddH N β i).field y) =
    -pairRead β k (reading β x i) (reading β y i) := by
  have t (u v : ℂ) : Complex.I * u * (Complex.I * v) = -1 * (u*v) := by
    rw [mul_mul_mul_comm,Complex.I_mul_I]
  simp only [pairRead,oddH,t]
  rw [expect_factor,neg_one_mul]

lemma sameLag (A : Mark N) (β : ℝ) (k : ℤ) {u v : Site N}
    (l : x-y = u-v) :
    pairRead β k (A.field x) (A.field y) = pairRead β k (A.field u) (A.field v) := by
  have d : y + (u-x) = v := by
    rw [show y+(u-x) = u-(x-y) by abel,l];abel
  rw [move_pair A A β k x y (u-x),move_pair A A β k u v 0,d,add_sub_cancel,add_zero,add_zero]

lemma linkLag (N : Shape) (t s : ℤ) :
    clockStep N t - reflectSite (clockStep N (t+s)) = clockStep N (2*t+s+1) := by
  funext l
  by_cases q : l = 2
  · subst l
    rw [Pi.sub_apply,time_read]
    simp only [clockStep,Pi.single_eq_same,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    ring
  simp [clockStep,reflectSite,rev,Half.mirror,q]

lemma siteOdd (e : (N 2).val = Plane.gap r 0) (i : Signal N)
    (β : ℝ) (h : LinkRP.margin r 2 x) (U : Field N) :
    (oddH N β i).field x (LinkRP.fill ((panel e).near U)) = (oddH N β i).field x U := by
  have z (j : Axis) (w : Corners) :
      blades (LinkRP.fill ((panel e).near U)) x j w = blades U x j w :=
    panel_leaf_same e U h _ _ _ _
  simp only [oddH,reading,i.dep x _ U z]

end YMCS.Marked.XJ.Match
end

/-! ## Signs -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {t : ℕ} {z : Site N}

/-- The site cut enforces the sign at even displacements. -/
lemma even_sign (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (l : x-y = clockStep N (2*(t:ℤ)+2)) (h : 3 ≤ t) (g : 2*t < r) :
    (pairRead β k (reading β x i) (reading β y i)).re ≤ 0 := by
  let A := oddH N β i
  have room : LinkRP.margin r 2 (clockStep N t) := by
    have a := edge_room (m:=1) (d:=t) (panel_cut e) (by omega) (by omega)
    unfold LinkRP.margin at *
    omega
  have w := panel_positive e b k (A.cont _) (siteOdd e i β room)
  simp only [A.shift,A.reflect,← clock_add] at w
  have s : x-y = clockStep N t - reflectSite (clockStep N ((t:ℤ)+1)) := by
    rw [linkLag,l]; congr 1
  change 0 ≤ pairRead β k (A.field (clockStep N t))
    (A.field (reflectSite (clockStep N ((t:ℤ)+1)))) at w
  rw [← sameLag A β k s,odd_pair] at w
  exact neg_nonneg.mp (show 0 ≤ -(pairRead β k (reading β x i) (reading β y i)).re from w.1)

/-- The link cut supplies the opposite of an entire later reflected square. -/
lemma odd_sign (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (l : x-y = clockStep N (2*(t:ℤ)+1)) (h : 3 ≤ t)
    (g : LinkRP.margin (r+1) t z) :
    (pairRead β k (reading β x i) (reading β y i)).re ≤ -(normRP β k (reading β z i))^2 := by
  let A := oddH N β i
  have u := A.uniform (panel_cut e) b k h g
  have room := Mark.clock_room (panel_cut e) (t:=(t:ℤ)) (by omega)
    (by unfold LinkRP.margin at g; omega)
  have v : normRP β k (A.field z)^2 ≤ normRP β k (A.field (clockStep N t))^2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [odd_norm, (A.early (panel_cut e) _ room).square b k] at v
  change _ ≤ A.column β k _ at v
  have s : x-y = clockStep N t - reflectSite (clockStep N t) := by
    simpa only [add_zero] using l.trans (linkLag N t 0).symm
  rw [A.pair_at β k _ 0,add_zero,add_zero,← sameLag A β k s,odd_pair,Complex.neg_re] at v
  linarith

end YMCS.Marked.XJ.Match
end

/-! ## Posts -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- Two lists of sites on one time line. The offsets differ in parity. -/
def post (N : Shape) (u : Fin n) (l : ℕ) :=
  pivot N + clockStep N (16*(u.val:ℤ)+l)

lemma post_lag (N : Shape) (u v : Fin n) (l j : ℕ) :
    post N u l - post N v j =
    clockStep N (16*(u.val:ℤ)+l-(16*(v.val:ℤ)+j)) := by
  unfold post
  rw [add_sub_add_left_eq_sub,sub_eq_add_neg,← clock_neg,← clock_add,sub_eq_add_neg]

def hpair (β : ℝ) (k : ℤ) (i : Signal N) (x y : Site N) :=
  (pairRead β k (reading β x i) (reading β y i)).re

lemma hpair_comm (β : ℝ) (k : ℤ) (i : Signal N) (x y : Site N) :
    hpair β k i x y = hpair β k i y x := by
  simp only [hpair,pairRead,mul_comm]

variable {z : Site N}
lemma post_even (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (room : 16*n ≤ r) (l : ℕ) (u v : Fin n) (q : u ≠ v) :
    hpair β k i (post N u l) (post N v l) ≤ 0 := by
  wlog w : v < u generalizing u v
  · rw [hpair_comm]; exact this v u (Ne.symm q) (by omega)
  apply even_sign (t:=8*(u.val-v.val)-1) e i b k _ (by omega) (by omega)
  rw [post_lag];congr 1;omega

lemma post_odd (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (room : LinkRP.margin (r+1) (8*n) z) (u v : Fin n) :
    hpair β k i (post N u 7) (post N v 0) ≤ -(normRP β k (reading β z i))^2 := by
  unfold LinkRP.margin at room
  by_cases h : v ≤ u
  · apply odd_sign (t:=8*(u.val-v.val)+3) e i b k _ (by omega) (by unfold LinkRP.margin;omega)
    rw [post_lag];congr 1;omega
  rw [hpair_comm]
  apply odd_sign (t:=8*(v.val-u.val)-4) e i b k _ (by omega) (by unfold LinkRP.margin;omega)
  rw [post_lag];congr 1;omega

end YMCS.Marked.XJ.Match
end

/-! ## Array -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


abbrev Rows (n : ℕ) := Fin n × Bool
def hub (N : Shape) (s : Rows n) := post N s.1 (if s.2 then 7 else 0)

variable {z : Site N} {B : ℝ}

lemma same_row (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (room : 16*n ≤ r) (t : AllPairs N β k B) (l : ℕ) (u v : Fin n) :
    hpair β k i (post N u l) (post N v l) ≤ if v = u then B else 0 := by
  split
  · have h := t (post N u l) (post N v l) i i
    exact (Complex.re_le_norm _).trans h
  exact post_even e i b k room l u v (Ne.symm ‹_›)

lemma row_sum (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (room : LinkRP.margin (r+1) (8*n) z) (t : AllPairs N β k B) (u : Rows n) :
    (∑ v : Rows n, hpair β k i (hub N u) (hub N v)) ≤ B - n*(normRP β k (reading β z i))^2 := by
  have w : 16*n ≤ r := by unfold LinkRP.margin at room; omega
  rw [Fintype.sum_prod_type]
  apply le_trans (b := ∑ v : Fin n, ((if v = u.1 then B else 0) - (normRP β k (reading β z i))^2))
  · apply Finset.sum_le_sum
    rintro v -
    rcases u with ⟨u,_|_⟩ <;> simp only [Fintype.sum_bool,hub,Bool.false_eq_true,if_true,if_false]
    · linarith only [same_row e i b k w t 0 u v,post_odd e i b k room v u,
        hpair_comm β k i (post N u 0) (post N v 7)]
    linarith only [same_row e i b k w t 7 u v,post_odd e i b k room u v]
  simp [Finset.sum_sub_distrib]

lemma rows_sum (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 ≤ β) (k : ℤ)
    (room : LinkRP.margin (r+1) (8*n) z) (t : AllPairs N β k B) :
    (∑ u : Rows n, ∑ v : Rows n, hpair β k i (hub N u) (hub N v)) ≤
      (2*n:ℝ) * (B - n*(normRP β k (reading β z i))^2) := by
  refine (Finset.sum_le_sum (s:=univ) (fun u _ => row_sum e i b k room t u)).trans_eq ?_
  simp [Rows,Fintype.card_prod,mul_comm]
  ring

end YMCS.Marked.XJ.Match
end

/-! ## Column -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Chart
variable {f : Chart.Probe} {s u v l : ℕ}

/-- Replicate in space only. The test can read every time slice. -/
theorem duplicate (b : 0 ≤ β) (k : ℤ) (h : 0 < m)
    (x : block l 0 f) (y : block l 1 f)
    (hs : span l m ≤ s) (hu : span l m ≤ u) (hv : span l m ≤ v) :
    readout β k (dim s u v) f ^ ((2*m)*(2*m)) ≤
    readout β k (dim s (span l m) (span l m)) (expand l 0 m (expand l 1 m f)) *
      Real.exp (penalty β k u (span l m) s (span l m) +
        ((2*m:ℕ):ℝ) * penalty β k v (span l m) u s) := by
  have a := span_large l h
  exact Unpaired.chain (readout_nn _ _ _ _) _ _
    (shorten_one b k h y hv (a.trans hu) (a.trans hs))
    (shorten_zero b k h (x.next (by decide : (1:Axis) ≠ 0) m) hu (a.trans hs) a)

lemma root_exp {X Y u v A R V C : ℝ} (h : 0 < a) (g : 0 < m)
    (q : X^((2*m)*(2*m)) ≤ Y * Real.exp (u + ((2*m:ℕ):ℝ)*v))
    (t : Y ≤ Real.exp (A + R*V*beta 1 a))
    (r : (a*A + R*V*4 + a*u + (a*((2*m:ℕ):ℝ))*v) / (a*((2*m:ℕ):ℝ))^2 ≤ C) :
    X ≤ Real.exp (C*a) := by
  have c : 0 < (2*m)*(2*m) := by positivity
  apply le_of_pow_le_pow_left₀ (n:=(2*m)*(2*m)) c.ne' (Real.exp_pos _).le
  refine q.trans ((mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_nat_mul, Real.exp_le_exp,beta,mul_one,Nat.cast_mul]
  rw [div_le_iff₀ (by positivity)] at r
  rw [← mul_le_mul_iff_right₀ h]
  field_simp
  push_cast at *
  linarith only [r]

end YMCS.Marked.XJ.Match
end

/-! ## ColumnCost -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Chart
lemma grow {c a : ℝ} (p : 0 ≤ c) (h : 0 ≤ a) (t : c*a ≤ 1) :
    Real.exp (c*a) ≤ 1 + (Real.exp 1*c)*a := by
  have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(c*a))) (Real.exp_pos (c*a)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at z
  have v := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr t) (mul_nonneg p h)
  linarith

/-- Uniform linear accuracy on an entire column of fixed spatial width. -/
theorem column_unit (k : ℤ) (h : L ∈ sizes) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ f : Chart.Probe,
      block l 0 f → block l 1 f →
      readout (beta 1 o.a) k o.sides f ≤ 1 + C*o.a := by
  obtain ⟨δ,p,d⟩ := fits_arm h l
  let S := physicalArm h 2
  let U := commonArm l L p
  obtain ⟨u,x⟩ := arm_limit (physicalArm h 0) U S U (spacing L) k
  obtain ⟨v,y⟩ := arm_limit (physicalArm h 1) U (physicalArm h 0) S (spacing L) k
  have g := rect_limit S U U (spacing L)
  obtain ⟨A,R,m⟩ := mesh_mass k (rect_pos S U U) g
  have V := Shell.MarkFlow.ratio_limit g
  have j : Tendsto (fun o : Mesh 1 => o.a * ((2*blocks δ o:ℕ):ℝ)) (approach thermalNode L)
      (𝓝 (2*δ)) := by
    refine ((block_length (r:=id) (spacing L) p).const_mul 2).congr fun o => ?_
    simp only [id_eq,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have t := spacing L
  have r := ((((t.mul_const A).add ((V.const_mul R).mul_const 4)).add
    (t.mul x)).add (j.mul y)).div (j.pow 2) (by positivity)
  let Z := (0*A + R*Shell.MarkFlow.boxRatio (rect_size S U U)*4 + 0*u + 2*δ*v) / (2*δ)^2
  let C := |Z|+1
  have q : Z < C := by unfold C; linarith [le_abs_self Z]
  have c : 0 ≤ C := by unfold C; positivity
  have w := t.const_mul C
  rw [mul_zero] at w
  refine ⟨Real.exp 1*C,mul_nonneg (Real.exp_pos _).le c,?_⟩
  filter_upwards [d,m,r.eventually (gt_mem_nhds q),w.eventually (gt_mem_nhds zero_lt_one)]
    with o e a b l₀ f f₀ f₁
  have s := duplicate (beta_pos o).le k (blocks_pos δ o) f₀ f₁ (e 2) (e 0) (e 1)
  rw [identity_dim] at s
  exact (root_exp o.pos (blocks_pos δ o) s (a _) b.le).trans (grow c o.pos.le l₀.le)

end YMCS.Marked.XJ.Match
end

/-! ## Damp -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- Keep the sign. The tail can be estimated with any chosen number
of local plaquette factors. -/
def damp (q : ℕ) (T : ℝ) (z : ℂ) := z / (1+ (‖z‖/T)^q : ℝ)

variable {q : ℕ} {T : ℝ}
lemma damp_factor (h : 0 < T) (q : ℕ) (z : ℂ) :
    0 < 1+(‖z‖/T)^q := by positivity

lemma damp_cont (h : 0 < T) (q : ℕ) : Continuous (damp q T) := by
  exact continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.add
    ((continuous_id.norm.div_const T).pow q))) (fun z =>
      Complex.ofReal_ne_zero.mpr (damp_factor h q z).ne')

lemma damp_le (h : 0 < T) (q : ℕ) (z : ℂ) : ‖damp q T z‖ ≤ ‖z‖ := by
  rw [damp,norm_div,Complex.norm_real,Real.norm_of_nonneg (damp_factor h q z).le]
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (by positivity))

lemma damp_clip (h : 0 < T) (b : 1 ≤ q) (z : ℂ) : ‖damp q T z‖ ≤ T := by
  rcases le_total ‖z‖ T with g|g
  · exact (damp_le h q z).trans g
  rw [damp,norm_div,Complex.norm_real,Real.norm_of_nonneg (damp_factor h q z).le,
    div_le_iff₀ (damp_factor h q z),mul_comm,← div_le_iff₀ h]
  exact (pow_one (‖z‖/T)).symm.le.trans ((pow_le_pow_right₀ ((one_le_div h).mpr g) b).trans
    (le_add_of_nonneg_left zero_le_one))

lemma damp_tail (h : 0 < T) (q : ℕ) (z : ℂ) :
    z - damp q T z = ((T:ℂ)^q)⁻¹ * ((‖z‖:ℂ)^q * damp q T z) := by
  have t := Complex.ofReal_ne_zero.mpr (damp_factor h q z).ne'
  have v := Complex.ofReal_ne_zero.mpr h.ne'
  unfold damp
  field_simp
  push_cast
  rw [add_sub_cancel_left,div_pow]
  field_simp

def clipped (q : ℕ) (T β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :=
  damp q T (reading β x i U)

lemma clip_cont (h : 0 < T) (q : ℕ) (β : ℝ) (x : Site N) (i : Signal N) :
    Continuous (clipped q T β x i) := (damp_cont h q).comp (reading_cont ..)

lemma real_clip (q : ℕ) (T β : ℝ) (x : Site N) (i : Signal N) (U : Field N) :
    conj (clipped q T β x i U) = clipped q T β x i U := by
  simp only [clipped,damp,map_div₀,real_reading,Complex.conj_ofReal]

end YMCS.Marked.XJ.Match
end

/-! ## Hot -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- Record the exact powers of β before taking a signed expectation. -/
def Hot (β : ℝ) (m : ℕ) (F : Field N → ℂ) :=
  ∃ G : Field N → ℂ, Heated m G ∧ ∀ U, F U = (16*(β:ℂ))^m * G U

lemma Hot.empty (N : Shape) (β : ℝ) : Hot β 0 (fun _ : Field N => 1) :=
  ⟨_,Heated.empty,by simp⟩

structure Shrink (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  small : ∀ z, ‖f z‖ ≤ ‖z‖

variable {f : ℂ → ℂ}
lemma shrink_id : Shrink id := ⟨continuous_id,fun _ => le_rfl⟩
lemma shrink_abs : Shrink (fun z => (‖z‖:ℂ)) :=
  ⟨Complex.continuous_ofReal.comp continuous_norm,fun _ => by simp⟩

lemma shrink_damp {T : ℝ} (h : 0 < T) (q : ℕ) : Shrink (damp q T) :=
  ⟨damp_cont h q,damp_le h q⟩

lemma Shrink.heat (s : Shrink f) (w : Wide N) (b : 0 < β) (i : Signal N) :
    HeatFactor (fun U => f (reading β (pivot N) i U) / (16*(β:ℂ))) := by
  have h := i.heat w
  have y (U : Field N) : reading β (pivot N) i U = (16*(β:ℂ)) * i.bare (pivot N) U := rfl
  have z (U : Field N) : ‖f (reading β (pivot N) i U) / (16*(β:ℂ))‖ ≤
      ‖i.bare (pivot N) U‖ := by
    have t : 0 < ‖16*(β:ℂ)‖ := by
      exact norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr b.ne'))
    rw [norm_div,div_le_iff₀ t,mul_comm,← norm_mul,← y]
    exact s.small _
  refine ⟨⟨((s.cont.comp (reading_cont ..)).div_const _).measurable,
      fun U => (z U).trans (h.1.small U),?_⟩,fun U => (z U).trans (h.2 U)⟩
  intro U V g
  rw [y,y,h.1.localize U V g]

lemma Hot.insert (t : Hot β m F) (w : Wide N) (b : 0 < β) (s : Shrink f) (x : Site N) (i : Signal N) :
    Hot β (m+1) (fun U => f (reading β x i U) * F U) := by
  obtain ⟨G,g,h⟩ := t
  refine ⟨_,g.insert x (s.heat w b i),?_⟩
  intro U
  dsimp only
  rw [shifted_reading,add_sub_cancel,h,pow_succ]
  have v := Complex.ofReal_ne_zero.mpr b.ne'
  field_simp

end YMCS.Marked.XJ.Match
end

/-! ## HotPower -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {f : ℂ → ℂ} {B T : ℝ}
lemma Hot.one (w : Wide N) (b : 0 < β) (s : Shrink f) (x : Site N) (i : Signal N) :
    Hot β 1 (fun U => f (reading β x i U)) := by
  simpa only [mul_one] using (Hot.empty N β).insert w b s x i

lemma Hot.power (t : Hot β m F) (w : Wide N) (b : 0 < β) (s : Shrink f) (x : Site N)
    (i : Signal N) (q : ℕ) : Hot β (m+q) (fun U => f (reading β x i U)^q * F U) := by
  induction q with
  | zero => simpa using t
  | succ q ih =>
    simpa only [pow_succ',mul_assoc,Nat.add_assoc] using ih.insert w b s x i

def priceH (d : ℕ) (B : ℝ) := (16*heatFee d)^d * baseBound d B

lemma Hot.bound (t : Hot β d F) (a : Products β k N d B) (b : 0 < β) (h : 0 < d) :
    ‖expectation β k F‖ ≤ priceH d B := by
  obtain ⟨G,g,v⟩ := t
  rw [funext v,expect_factor,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg b.le]
  refine (mul_le_mul_of_nonneg_left (g.bound a b h le_rfl) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,priceH]
  norm_num
  field_simp
  exact .inl trivial

lemma clip_tail (a : Products β k N (2+n) B) (b : 0 < β) (w : Wide N)
    (h : 0 < T) (s : Shrink f) (x y : Site N) (i j : Signal N) :
    ‖pairRead β k (fun U => reading β x i U - clipped n T β x i U)
      (fun U => f (reading β y j U))‖ ≤ priceH (2+n) B / T^n := by
  have z := ((Hot.one w b s y j).insert w b (shrink_damp h n) x i).power w b shrink_abs x i n
  have v := z.bound a b (by omega)
  simp only [pairRead,clipped,damp_tail h,mul_assoc]
  rw [expect_factor,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right v (by positivity)

theorem signal_budget (k : ℤ) (h : L ∈ sizes) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      AllPairs w.sides (beta 1 w.a) k B := by
  obtain ⟨B,_,h₀⟩ := all_products k h (by decide : 0 < 2)
  refine ⟨|priceH 2 B|,abs_nonneg _,?_⟩
  filter_upwards [h₀,wide_eventually h] with o p w x y i j
  have z := (Hot.one w (beta_pos o) shrink_id y j).insert w (beta_pos o) shrink_id x i
  exact (z.bound p (beta_pos o) (by decide)).trans (le_abs_self _)

end YMCS.Marked.XJ.Match
end

/-! ## ClipPair -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {B T : ℝ}
lemma pair_swap (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :
    pairRead β k F G = pairRead β k G F := by simp only [pairRead,mul_comm]

lemma pair_minus {F' : Field N → ℂ} (β : ℝ) (k : ℤ) (f : Continuous F)
    (v : Continuous F') (g : Continuous G) :
    pairRead β k (fun U => F U - F' U) G =
    pairRead β k F G - pairRead β k F' G := by
  simp only [pairRead, sub_mul]
  exact (lin_sub β k (f.mul g) (v.mul g)).symm

theorem clip_pair (a : Products β k N (2+n) B) (b : 0 < β) (w : Wide N)
    (h : 0 < T) (x y : Site N) (i : Signal N) :
    (pairRead β k (clipped n T β x i) (clipped n T β y i)).re ≤
      hpair β k i x y + 2 * (priceH (2+n) B / T^n) := by
  have t := clip_tail a b w h shrink_id x y i i
  have u := clip_tail a b w h (shrink_damp h n) y x i i
  change ‖pairRead β k _ (reading β y i)‖ ≤ _ at t
  change ‖pairRead β k _ (clipped n T β x i)‖ ≤ _ at u
  rw [pair_minus β k (reading_cont ..) (clip_cont h ..) (reading_cont ..)] at t
  rw [pair_minus β k (reading_cont ..) (clip_cont h ..) (clip_cont h ..),
    pair_swap β k (reading β y i),pair_swap β k (clipped n T β y i)] at u
  have z := (Complex.abs_re_le_norm _).trans t
  have r := (Complex.abs_re_le_norm _).trans u
  rw [Complex.sub_re] at z r
  unfold hpair
  linarith only [(abs_le.mp z).1,(abs_le.mp r).1]

end YMCS.Marked.XJ.Match
end

/-! ## Tube -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Chart

def Tube (l : ℕ) (F : Field N → ℂ) :=
  ∀ (d : Axis), d ≠ 2 → ∀ U V : Field N,
    (∀ y : Site N, ∀ j, (y d).val < l → U (y,j) = V (y,j)) → F U = F V

def packed (β : ℝ) (n q : ℕ) (T : ℝ) (i : Signal N) (U : Field N) :=
  ∑ j : Rows n, clipped q T β (hub N j) i U

lemma packed_cont {T : ℝ} (h : 0 < T) (β : ℝ) (i : Signal N) (n q : ℕ) :
    Continuous (packed (N:=N) β n q T i) :=
  continuous_finsetSum _ (fun _ _ => clip_cont h ..)

lemma packed_real (β T : ℝ) (n q : ℕ) (i : Signal N) (U : Field N) :
    conj (packed β n q T i U) = packed β n q T i U := by
  simp only [packed,map_sum,real_clip]

lemma packed_small {T : ℝ} {q : ℕ} (h : 0 < T) (a : 1 ≤ q)
    (β : ℝ) (n : ℕ) (i : Signal N) (U : Field N) :
    ‖packed β n q T i U‖ ≤ (2*n:ℝ)*T := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => damp_clip h a
    (reading β (hub N j) i U))).trans_eq ?_)
  simp [Rows,mul_comm]

lemma h_tube (w : Wide N) (β : ℝ) (i : Signal N) (s : ℤ) :
    Tube 7 (reading β (pivot N + clockStep N s) i) := by
  intro d b U V g
  rw [← shifted_reading,← shifted_reading]
  have z := (i.heat w).1.localize (U:=slide (clockStep N s) U) (V:=slide (clockStep N s) V)
  unfold reading
  rw [z]
  intro x j q
  refine g (x+clockStep N s) j ?_
  simpa only [Pi.add_apply,clockStep,Pi.single_eq_of_ne b,add_zero] using q d

lemma packed_tube (w : Wide N) (β T : ℝ) (i : Signal N) (n q : ℕ) :
    Tube 7 (packed (N:=N) β n q T i) := by
  intro d b U V g
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (damp q T) (h_tube w β i _ d b U V g)

end YMCS.Marked.XJ.Match
end

/-! ## TubeMask -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Chart
variable {l : ℕ} {M C : ℝ}

def SquareProbe (β : ℝ) (k : ℤ) (N : Shape) (l : ℕ) (D : ℝ) :=
  ∀ f : Chart.Probe, block l 0 f → block l 1 f → readout β k N f ≤ 1+D

def complement (g : Continuous F) (p : 0 < M) (f : ∀ U, ‖F U‖ ≤ M) : Chart.Probe where
  f U := 1 - ((F (unpack U)).re / M)^2
  meas := measurable_const.sub ((((Complex.continuous_re.comp g).measurable.comp
    unpack_meas).div_const M).pow_const 2)
  pos U := by
    have z := (Complex.abs_re_le_norm (F (unpack U))).trans (f _)
    rw [sub_nonneg,div_pow,div_le_one (by positivity)]
    nlinarith [sq_abs (F (unpack U)).re, mul_self_le_mul_self (abs_nonneg _) z]
  hi _ := sub_le_self _ (sq_nonneg _)

lemma complement_block (g : Continuous F) (p : 0 < M) (f : ∀ U, ‖F U‖ ≤ M)
    (s : Tube l F) (d : Axis) (h : d ≠ 2) : block l d (complement g p f) := by
  intro U V e
  have z : F (unpack U) = F (unpack V) := s d h _ _ fun x i b =>
    e (fun t => (x t).val) i b.le (fun _ => b)
  simp only [complement,z]

lemma complement_read (b : 0 ≤ β) (k : ℤ) (g : Continuous F) (p : 0 < M)
    (f : ∀ U, ‖F U‖ ≤ M) (h : ∀ U, conj (F U) = F U) :
    readout β k N (complement g p f) = ‖1 - (M:ℂ)⁻¹^2 * pairRead β k F F‖ := by
  have t (U : Field N) : ((F U).re:ℂ) = F U := by
    have v := congrArg Complex.im (h U)
    rw [Complex.conj_im] at v
    exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)
  simp only [readout,complement,unpack_input,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_div,t]
  have z (U : Field N) : (F U / (M:ℂ))^2 = (M:ℂ)⁻¹^2 * (F U * F U) := by
    rw [div_eq_mul_inv]; ring
  simp only [z]
  have v : Continuous (fun U => (M:ℂ)⁻¹^2 * (F U * F U)) := continuous_const.mul (g.mul g)
  rw [← lin_sub β k (continuous_const (y:=(1:ℂ))) v,normalized b,expect_factor]
  rfl

theorem column_lower (b : 0 ≤ β) (t : SquareProbe β k N l C)
    (g : Continuous F) (p : 0 < M) (f : ∀ U, ‖F U‖ ≤ M)
    (s : Tube l F) (h : ∀ U, conj (F U) = F U) :
    -(C * M^2) ≤ (pairRead β k F F).re := by
  have z := t _ (complement_block g p f s 0 (by decide)) (complement_block g p f s 1 (by decide))
  rw [complement_read b k g p f h] at z
  have v := (Complex.re_le_norm _).trans z
  rw [← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.sub_re,Complex.one_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,inv_pow,inv_mul_eq_div] at v
  rw [← neg_mul]
  exact (le_div_iff₀ (by positivity : 0 < M^2)).mp (by linarith)

end YMCS.Marked.XJ.Match
end

/-! ## Compare -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {B C T : ℝ} {q : ℕ}

lemma pair_sum {ι : Type} [Fintype ι] {A : ι → Field N → ℂ} (β : ℝ) (k : ℤ)
    (h : ∀ j, Continuous (A j)) (f : Continuous F) :
    pairRead β k (fun U => ∑ j, A j U) F = ∑ j, pairRead β k (A j) F := by
  simp only [pairRead,Finset.sum_mul]
  exact (sum_mean β k _ (fun j => (h j).mul f)).symm

lemma pack_sum (β : ℝ) (k : ℤ) (h : 0 < T) (n q : ℕ) (i : Signal N) :
    (pairRead β k (packed (N:=N) β n q T i) (packed β n q T i)).re =
      ∑ u : Rows n, ∑ v : Rows n,
        (pairRead β k (clipped q T β (hub N u) i) (clipped q T β (hub N v) i)).re := by
  let A := fun u : Rows n => clipped q T β (hub N u) i
  have g (u : Rows n) : Continuous (A u) := clip_cont h ..
  change (pairRead β k (fun U => ∑ j, A j U) (fun U => ∑ j, A j U)).re = _
  have a : Continuous (fun U => ∑ j, A j U) := packed_cont h ..
  rw [pair_sum β k g a,Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [pair_swap,pair_sum β k g (g u),Complex.re_sum]
  exact sum_congr rfl fun v _ => congrArg Complex.re (pair_swap β k (A v) (A u))

lemma pack_upper (a : Products β k N (2+q) B) (b : 0 < β) (w : Wide N)
    (h : 0 < T) (n : ℕ) (i : Signal N) :
    (pairRead β k (packed (N:=N) β n q T i) (packed β n q T i)).re ≤
    (∑ u : Rows n, ∑ v : Rows n, hpair β k i (hub N u) (hub N v)) +
      (2*n:ℝ)^2 * (2*(priceH (2+q) B / T^q)) := by
  rw [pack_sum β k h]
  refine (sum_le_sum (s:=univ) (fun u _ => sum_le_sum (s:=univ)
    (fun v _ => clip_pair a b w h (hub N u) (hub N v) i))).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Rows,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma pack_lower (t : SquareProbe β k N 7 C) (b : 0 < β) (w : Wide N)
    (h : 0 < T) (u : 0 < n) (v : 1 ≤ q) (i : Signal N) :
    -(C * ((2*n:ℝ)*T)^2) ≤
      (pairRead β k (packed (N:=N) β n q T i) (packed β n q T i)).re :=
  column_lower b.le t (packed_cont h ..) (by positivity) (packed_small h v β n i)
    (packed_tube w β T i n q) (packed_real β T n q i)

end YMCS.Marked.XJ.Match
end

/-! ## Gain -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {A B C T : ℝ} {q : ℕ} {z : Site N}

/-- Finite-lattice gain. B pays for a single coincident insertion,
C bounds the column mask excess, and the last term restores the tails. -/
theorem gain (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 < β)
    (w : Wide N) (t : AllPairs N β k B) (s : SquareProbe β k N 7 C)
    (a : Products β k N (2+q) A) (h : 0 < T) (v : 1 ≤ q)
    (u : 0 < n) (room : LinkRP.margin (r+1) (8*n) z) :
    normRP β k (reading β z i)^2 ≤ B/n + 2*C*T^2 + 4*(priceH (2+q) A / T^q) := by
  have j := (pack_lower s b w h u v i).trans ((pack_upper a b w h n i).trans
    (add_le_add_left (rows_sum e i b.le k room t) _))
  have y : (0:ℝ) < n := by exact_mod_cast u
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*(n:ℝ))
  rw [mul_add,mul_add,show 2*(n:ℝ)*(B/n) = 2*B by field_simp]
  apply le_of_mul_le_mul_left _ y
  linarith only [j]

def powerGain (q : ℕ) := (q:ℝ)/(2+q:ℝ)
def levelAt (a : ℝ) (q : ℕ) := a^(-(1/(2+q:ℝ)))

lemma root_power (a₀ : 0 < a) (q : ℕ) :
    (levelAt a q)^q = (a^powerGain q)⁻¹ := by
  rw [levelAt,← Real.rpow_mul_natCast a₀.le,← Real.rpow_neg a₀.le,powerGain]
  congr 1; ring

lemma root_square (a₀ : 0 < a) (q : ℕ) :
    a * (levelAt a q)^2 = a^powerGain q := by
  rw [levelAt,← Real.rpow_mul_natCast a₀.le]
  conv_lhs => lhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add a₀,powerGain]
  congr 1
  push_cast
  field_simp
  ring

lemma rate_large (v : 0 < a) (u : a ≤ 1) (q : ℕ) : a ≤ a^powerGain q := by
  calc
    _ = a^(1:ℝ) := (Real.rpow_one a).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge v u
      ((div_le_one (by positivity : (0:ℝ) < 2+q)).mpr (by linarith))

end YMCS.Marked.XJ.Match
end

/-! ## Amplitude -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {q : ℕ} {ρ B C P : ℝ}

lemma scaled_rate (v : 0 < a) (u : a ≤ 1) (j : 0 ≤ B) (l : 0 < ρ)
    (t : ρ ≤ (d:ℝ)*a) (y : 8 ≤ d) (q : ℕ) (C P : ℝ) :
    B/((d/8:ℕ):ℝ) + 2*(C*a)*(levelAt a q)^2 + 4*(P/(levelAt a q)^q) ≤
      (16*B/ρ + 2*C + 4*|P|) * a^powerGain q := by
  let n := ((d/8:ℕ):ℝ)
  have g : 0 < n := Nat.cast_pos.mpr (by omega)
  have z : (d:ℝ) ≤ 16*n := by unfold n;exact_mod_cast (show d ≤ 16*(d/8) by omega)
  have k₀ : B/n ≤ 16*B/ρ*a := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ g l]
    have f := mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_right z v.le)) j
    linarith
  have i := k₀.trans (mul_le_mul_of_nonneg_left (rate_large v u q) (by positivity))
  have p := mul_le_mul_of_nonneg_right (le_abs_self P) (Real.rpow_nonneg v.le (powerGain q))
  rw [root_power v,div_inv_eq_mul,
    show 2*(C*a)*(levelAt a q)^2 = 2*C*a^powerGain q by rw [← root_square v];ring]
  unfold n at i
  linarith

/-- Uniform suppression of the uncentered, unrescaled time-odd square.
The exponent q/(q+2) can be as close to one as desired. -/
theorem odd_amplitude (k : ℤ) (h : L ∈ sizes) (l : 0 < ρ) (vq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 → ρ ≤ (d:ℝ)*w.a →
      ∀ z : Site w.sides, LinkRP.margin (r+1) d z →
      ∀ i : Signal w.sides,
        normRP (beta 1 w.a) k (reading (beta 1 w.a) z i)^2 ≤ K * w.a^powerGain q := by
  obtain ⟨B,j,u⟩ := signal_budget k h
  obtain ⟨C,f,v⟩ := column_unit k h 7
  obtain ⟨A,_,t⟩ := all_products k h (show 0 < 2+q by omega)
  refine ⟨16*B/ρ + 2*C + 4*|priceH (2+q) A|,by positivity,?_⟩
  filter_upwards [u,v,t,wide_eventually h,(spacing L).eventually (gt_mem_nhds zero_lt_one),
    (spacing L).eventually (gt_mem_nhds (show 0 < ρ/8 by positivity))]
    with w g a c big j₁ j₂ r d e b z m i
  have y : 8 ≤ d := by
    by_contra! q₀
    have t₁ : (d:ℝ) < 8 := by exact_mod_cast q₀
    linarith only [b,mul_lt_mul_of_pos_right t₁ w.pos,j₂]
  have x : 0 < levelAt w.a q := Real.rpow_pos_of_pos w.pos _
  exact (gain e i (beta_pos w) big g a c x vq (by omega : 0 < d/8)
    (by unfold LinkRP.margin at *;omega : LinkRP.margin (r+1) (8*(d/8)) z)).trans
    (scaled_rate w.pos j₁.le j l b y q C _)

end YMCS.Marked.XJ.Match
end

/-! ## Apply -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Shell.MarkFlow

def hSignal (N : Shape) (p : i ≠ 2) : Signal N where
  bare x := mark x i
  cont _ := Complex.continuous_ofReal.comp ((force_cont ..).div_const 16)
  shift x v U := by simp only [mark,translate];rfl
  real _ _ := Complex.conj_ofReal _
  odd x U := by simp only [mark,reflected_force p,neg_div,Complex.ofReal_neg]
  dep x U V h := by simp only [mark,force_dep h]
  heat w := mark_heat w i

lemma h_read (p : i ≠ 2) (β : ℝ) (x : Site N) :
    reading β x (hSignal N p) = H β x i := by
  funext U
  simp only [reading,hSignal,mark,H,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

lemma y_dep (β : ℝ) (x : Site N) (p : Label) (U V : Field N)
    (h : ∀ j w, blades U x j w = blades V x j w) :
    Y β U x p = Y β V x p := by
  have v (j : Axis) (s t : Bool) :
      leaf U x (j+1) (j+2) s t = leaf V x (j+1) (j+2) s t := h j (s,t)
  simp only [Y,clover,v]

lemma heat_split (h : HeatFactor F) : HeatFactor (fun U => F U / 16) := by
  have a (U : Field N) : ‖F U / 16‖ ≤ ‖F U‖ := by
    rw [norm_div]; exact div_le_self (norm_nonneg _) (by norm_num)
  exact ⟨⟨h.1.meas.div_const _,fun U => (a U).trans (h.1.small U),
    fun U V g => by rw [h.1.localize U V g]⟩,fun U => (a U).trans (h.2 U)⟩

def ySignal (N : Shape) (p : Label) (l : parity 2 p = -1) : Signal N where
  bare x U := baseY x p U / 16
  cont _ := (Y_continuous ..).div_const 16
  shift x v U := by simp only [baseY,Y_slide];rfl
  real x U := by
    simp only [baseY,map_div₀,map_ofNat]
    exact congrArg (· / (16:ℂ)) (show conj (Y 1 U x p) = Y 1 U x p from Y_real ..)
  odd x U := by
    simp only [baseY,reflectField,Y_mirror,Y_rev,l,neg_one_mul,neg_div];rfl
  dep x U V h := by simp only [baseY,y_dep 1 x p U V h]
  heat w := heat_split (clover_factor w p)

lemma y_read (p : Label) (l : parity 2 p = -1) (β : ℝ) (x : Site N) :
    reading β x (ySignal N p l) = fun U => Y β U x p := by
  funext U
  simp only [reading,ySignal,beta_Y]
  ring

end YMCS.Marked.XJ.Match
end

/-! ## Tensor -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- The reflected field may carry a tensor sign or unit phase. -/
structure Tensor (N : Shape) where
  atSite : Site N → Field N → ℂ
  sign : ℂ
  unit : ‖sign‖ = 1
  cont : ∀ x, Continuous (atSite x)
  shift : ∀ x v U, atSite x (slide v U) = atSite (x+v) U
  mirror : ∀ x U, conj (atSite x (reflectField U)) = sign * atSite (reflectSite x) U
  early : ∀ {r} (e : Cut N r) x, LinkRP.margin r 2 x → Early e (atSite x)

namespace Tensor
variable (A : Tensor N)

lemma uniform_mean (β : ℝ) (k : ℤ) (x y : Site N) :
    expectation β k (A.atSite x) = expectation β k (A.atSite y) := by
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _ (A.cont x)]
  simp only [A.shift,add_sub_cancel]

lemma mean_mirror (β : ℝ) (k : ℤ) (x : Site N) :
    conj (expectation β k (A.atSite x)) = A.sign * expectation β k (A.atSite (reflectSite x)) := by
  refine (conjugate_expectation β k (A.atSite x)).trans ?_
  change expectation β (-k) (fun U => conj (A.atSite x U)) = _
  rw [reflect_mean β k (show Continuous (fun U => conj (A.atSite x U))
    from Complex.continuous_conj.comp (A.cont x))]
  simp only [A.mirror,expect_factor]

def centered (β : ℝ) (k : ℤ) : Tensor N where
  atSite x := center β k (A.atSite x)
  sign := A.sign
  unit := A.unit
  cont x := (A.cont x).sub continuous_const
  shift x v U := by rw [center,center,A.shift,A.uniform_mean β k x (x+v)]
  mirror x U := by rw [center,map_sub,A.mirror,A.mean_mirror,center,mul_sub]
  early e x h := early_center β k (A.early e x h)

lemma unfold_pair (β : ℝ) (k : ℤ) (F : Field N → ℂ) (x : Site N) :
    ‖innerRP β k F (A.atSite x)‖ = ‖pairRead β k F (A.atSite (reflectSite x))‖ := by
  simp only [innerRP,A.mirror,mul_left_comm (F _) A.sign,expect_factor,norm_mul,
    A.unit,one_mul,pairRead]

lemma shifted (B : Tensor N) (β : ℝ) (k : ℤ) (x y v : Site N) :
    ‖pairRead β k (A.atSite x) (B.atSite y)‖ =
    ‖innerRP β k (A.atSite (x+v)) (B.atSite (reflectSite (y+v)))‖ := by
  have h : Continuous (fun U => A.atSite x U * B.atSite y U) := (A.cont x).mul (B.cont y)
  rw [B.unfold_pair,SplitGeometry.reflect_twice,pairRead,
    same_expectation (slide_law v) (fun U => density_slide _ U β k) _ h]
  simp only [A.shift,B.shift,pairRead]

end Tensor

end YMCS.Marked.XJ.Match
end

/-! ## TensorBudget -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


namespace Tensor
variable (A : Tensor N)

def Below (β : ℝ) (k : ℤ) (r d : ℕ) (M : ℝ) :=
  ∀ x, LinkRP.margin r d x → normRP β k (A.atSite x)^2 ≤ M

variable {A B : Tensor N}
lemma relax (h : LinkRP.margin r d x) (d₀ : 2 ≤ d) :
    LinkRP.margin r 2 x := by unfold LinkRP.margin at *; omega

lemma Below.centered (f : A.Below β k r d D) (e : Cut N r) (b : 0 ≤ β) (j : 2 ≤ d) :
    (A.centered β k).Below β k r d D := by
  intro x t
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (contract_center b k
    (A.early e _ (relax t j))) 2).trans (f x t)

theorem Below.mixed (f : A.Below β k r d D) (g : B.Below β k r d E)
    (e : Cut N r) (b : 0 ≤ β) (j : 2 ≤ d) (h : Apart r d x y) :
    ‖pairRead β k (A.atSite x) (B.atSite y)‖ ≤ Real.sqrt D * Real.sqrt E := by
  obtain ⟨v,hx,hy⟩ := place e h
  rw [A.shifted B β k x y v]
  refine (rp_schwarz b k (A.early e _ (relax hx j)) (B.early e _ (relax hy j))).trans ?_
  exact mul_le_mul (Real.le_sqrt_of_sq_le (f _ hx)) (Real.le_sqrt_of_sq_le (g _ hy))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem Below.pair (f : A.Below β k r d D) (g : B.Below β k r d D)
    (e : Cut N r) (b : 0 ≤ β) (j : 2 ≤ d) (h : Apart r d x y) :
    ‖pairRead β k (A.atSite x) (B.atSite y)‖ ≤ D := by
  obtain ⟨v,hx,_⟩ := place e h
  exact (f.mixed g e b j h).trans_eq (Real.mul_self_sqrt ((sq_nonneg _).trans (f _ hx)))

end Tensor

def oddTensor (β : ℝ) (s : Signal N) : Tensor N where
  atSite x := reading β x s
  sign := -1
  unit := by simp
  cont _ := reading_cont ..
  shift x v U := shifted_reading v β x s U
  mirror x U := by rw [real_reading,reflected_reading,neg_one_mul]
  early e _ h := reading_early e β s h

end YMCS.Marked.XJ.Match
end

/-! ## AllY -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open Shell.MarkFlow
def yTensor (N : Shape) (β : ℝ) (p : Label) : Tensor N where
  atSite x U := Y β U x p
  sign := parity 2 p
  unit := by unfold parity; split <;> simp
  cont _ := Y_continuous ..
  shift x v U := Y_slide ..
  mirror x U := by
    rw [show conj (Y β (reflectField U) x p) = _ from Y_real ..,reflectField,Y_mirror,Y_rev]
    rfl
  early e _ h := ⟨Y_continuous ..,fun U => by simp only [Y,clover,leaf_same e U h]⟩

lemma y_identity (p : Label) (l : parity 2 p = -1) (β : ℝ) (x : Site N) :
    (oddTensor β (ySignal N p l)).atSite x = (yTensor N β p).atSite x :=
  y_read p l β x

theorem Pairs.allY (p : Label) (b : 0 ≤ β) (e : Cut N r) (j : 2 ≤ d)
    (w : Pairs N β k D) : (yTensor N β p).Below β k r d D := by
  intro x h
  let A := yTensor N β p
  rw [(A.early e x (Tensor.relax h j)).square b k]
  refine (Complex.re_le_norm _).trans ?_
  rw [A.unfold_pair]
  have t := w x (reflectSite x) (.inl p) (.inl p)
  simp only [pairRead,raw_y] at t
  exact t

theorem Pairs.allY_centered (b : 0 ≤ β) (e : Cut N r) (j : 2 ≤ d)
    (w : Pairs N β k D) (p : Label) :
    (∀ x : Site N, LinkRP.margin r d x → normRP β k (fluctY β k x p)^2 ≤ D) :=
  (w.allY p b e j).centered e b j

end YMCS.Marked.XJ.Match
end

/-! ## Control -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- Two uniform estimates, one for the odd class and a crude bound for
every raw clover product. -/
structure Control (N : Shape) (β : ℝ) (k : ℤ) (r d : ℕ) (D B : ℝ) : Prop where
  cut : Cut N r
  nonneg : 0 < β
  room : 2 ≤ d
  odd : ∀ i : Signal N, (oddTensor β i).Below β k r d D
  raw : Pairs N β k B

variable {B : ℝ}
namespace Control
variable (t : Control N β k r d D B)
include t

theorem centeredOdd (i : Signal N) :
    ((oddTensor β i).centered β k).Below β k r d D :=
  (t.odd i).centered t.cut t.nonneg.le t.room

theorem yy (h : Apart r d x y) (p s : Label) :
    ‖pairRead β k (fluctY β k x p) (fluctY β k y s)‖ ≤ B := by
  have z := ((t.raw.allY p t.nonneg.le t.cut t.room).centered t.cut t.nonneg.le t.room).pair
    ((t.raw.allY s t.nonneg.le t.cut t.room).centered t.cut t.nonneg.le t.room)
    t.cut t.nonneg.le t.room h
  simp only [Tensor.centered,yTensor] at z
  exact z

theorem mixed (h : Apart r d x y) (p : i ≠ 2) (s : Label) :
    ‖pairRead β k (rawC β k x i) (fluctY β k y s)‖ ≤ Real.sqrt D * Real.sqrt B := by
  have z := (t.centeredOdd (hSignal N p)).mixed
    ((t.raw.allY s t.nonneg.le t.cut t.room).centered t.cut t.nonneg.le t.room)
    t.cut t.nonneg.le t.room h
  simp only [Tensor.centered,oddTensor,h_read] at z
  exact z

theorem hh (h : Apart r d x y) (p : i ≠ 2) (s : j ≠ 2) :
    ‖pairRead β k (rawC β k x i) (rawC β k y j)‖ ≤ D := by
  have z := (t.centeredOdd (hSignal N p)).pair (t.centeredOdd (hSignal N s))
    t.cut t.nonneg.le t.room h
  simp only [Tensor.centered,oddTensor,h_read] at z
  exact z

theorem shear (h : Apart r d x y) (p s : Label)
    (u : parity 2 p = -1) (v : parity 2 s = -1) :
    ‖pairRead β k (fluctY β k x p) (fluctY β k y s)‖ ≤ D := by
  have z := (t.centeredOdd (ySignal N p u)).pair (t.centeredOdd (ySignal N s v))
    t.cut t.nonneg.le t.room h
  simp only [Tensor.centered,oddTensor,y_read] at z
  exact z

end Control

end YMCS.Marked.XJ.Match
end

/-! ## Error -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


lemma mismatch (b : 0 < β) (k : ℤ) (x : Site N) (i : Axis) :
    errorAt β k x i =
      fun U => rawC β k x i U - (anomaly k / (β:ℂ)) * fluctY β k x (Cyclic.diag i) U := by
  have v := Complex.ofReal_ne_zero.mpr b.ne'
  funext U
  simp only [rawC,errorAt,fluctY,target,centeredQ,Cyclic.diag,q_y,expect_factor]
  field_simp

lemma fluct_cont (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    Continuous (fluctY β k x p) := (Y_continuous ..).sub continuous_const

lemma subtract_leg {P : Field N → ℂ} (β : ℝ) (k : ℤ) (z : ℂ) (f : Continuous F) (g : Continuous G)
    (v : Continuous (P : Field N → ℂ)) :
    pairRead β k (fun U => F U - z * G U) P =
    pairRead β k F P - z * pairRead β k G P := by
  have t : Continuous (fun U => z*G U) := continuous_const.mul g
  rw [pair_minus β k f t v]
  simp only [pairRead,mul_assoc,expect_factor]

theorem Control.residual {B : ℝ} (t : Control N β k r d D B)
    (h : Apart r d x y) (p : i ≠ 2) (s : Label) :
    ‖pairRead β k (errorAt β k x i) (fluctY β k y s)‖ ≤
    Real.sqrt D * Real.sqrt B + (‖anomaly k‖ / β) * B := by
  have u : Continuous (rawC β k x i) := (H_cont ..).sub continuous_const
  rw [mismatch t.nonneg,subtract_leg β k _ u (fluct_cont ..) (fluct_cont ..)]
  refine (norm_sub_le _ _).trans (add_le_add (t.mixed h p s) ?_)
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg t.nonneg.le]
  exact mul_le_mul_of_nonneg_left (t.yy h _ _) (div_nonneg (norm_nonneg _) t.nonneg.le)

end YMCS.Marked.XJ.Match
end

/-! ## Joint -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ρ : ℝ} {q : ℕ}

theorem joint (k : ℤ) (h : L ∈ sizes) (l : 0 < ρ) (v : 1 ≤ q) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 → ρ ≤ (d:ℝ)*w.a →
        Control w.sides (beta 1 w.a) k (r+1) d (K * w.a^powerGain q) B := by
  obtain ⟨K,z,x⟩ := odd_amplitude k h l v
  obtain ⟨B,f,t⟩ := pair_budget k h
  refine ⟨K,B,z,f,?_⟩
  filter_upwards [x,t,(spacing L).eventually (gt_mem_nhds (half_pos l))]
    with w g a b r d e p
  have u : 2 ≤ d := by
    by_contra! m
    have y : (d:ℝ) < 2 := by exact_mod_cast m
    linarith only [p,mul_lt_mul_of_pos_right y w.pos,b]
  exact ⟨panel_cut e,beta_pos w,u,fun i z h => g r d e p z h i,a⟩

theorem signed_gain (k : ℤ) (h : L ∈ sizes) (l : 0 < ρ) (v : 1 ≤ q) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 → ρ ≤ (d:ℝ)*w.a →
      ∀ x y : Site w.sides, Apart (r+1) d x y →
      let β := beta 1 w.a
      let D := K * w.a^powerGain q
      (∀ i j : Axis, i ≠ 2 → j ≠ 2 → ‖pairRead β k (rawC β k x i) (rawC β k y j)‖ ≤ D) ∧
      (∀ p s : Label, parity 2 p = -1 → parity 2 s = -1 →
        ‖pairRead β k (fluctY β k x p) (fluctY β k y s)‖ ≤ D) ∧
      (∀ i : Axis, i ≠ 2 → ∀ s : Label,
        ‖pairRead β k (errorAt β k x i) (fluctY β k y s)‖ ≤
        Real.sqrt D * Real.sqrt B + (‖anomaly k‖ / β) * B) := by
  obtain ⟨K,B,a,b,g⟩ := joint k h l v
  refine ⟨K,B,a,b,?_⟩
  filter_upwards [g] with w t r d e f x y m
  have z := t r d e f
  exact ⟨fun i j p s => z.hh m p s,z.shear m,fun i p s => z.residual m p s⟩

lemma rate_positive (v : 1 ≤ q) : 0 < powerGain q := by
  have : 0 < q := v
  unfold powerGain
  positivity

end YMCS.Marked.XJ.Match
end

/-! ## Additive -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.Operator
open WilsonSlice
attribute [local instance] mENorm
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {f g : Chart.Probe}
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison

def AdditiveRead (V : ℕ → Chart.Probe → Cut.Mat I) :=
  ∀ (r : ℕ) (f g h : Chart.Probe), (∀ U, f.f U + g.f U = h.f U) →
    V r f + V r g = V r h

lemma gate_add {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^l) F} (T : Gate (Plane.model p n h) I) :
    AdditiveRead (fun r f => T.value (sides N) (Chart.probe N r f)) := by
  intro r f g a b
  change T.value _ _ + T.value _ _ = T.value _ _
  rw [Gate.value,Gate.value,Gate.value,
    ← integral_add (T.integrable (Chart.probe N r f)) (T.integrable (Chart.probe N r g))]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [← add_smul]
  exact congrArg (· • T.sealed x) (b (tape N x))

end YMCS.Marked.XJ.Match
end

/-! ## Linear -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
set_option maxHeartbeats 500000 in
theorem joint_linear (p : 0 ≤ β) (l j a b : ℕ) :
    ∃ (H : Heat) (V : ℕ → Chart.Probe → Mat H.J), AdditiveRead V ∧ JointRead β l j a b H V := by
  let D := dim 1 a b
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (Plane.model (N := D) p j h)
  refine ⟨⟨I,u,inferInstance,T.heat (sides D),T.positive⟩,
    (fun r f => T.value (sides D) (Chart.probe D r f)),gate_add T,⟨?_,?_⟩,?_,?_⟩
  · intro m
    exact T.powers m
  · intro m n f g y z
    dsimp only
    rw [follow_probe D y z,T.join]
  · rintro (_|n) q
    · omega
    obtain ⟨z,w,_⟩ := trace_lower p j l (dim (n+1) a b)
    rw [Chart.signedSum,w,Complex.ofReal_re,← w,Plane.charged (Chart.height a b q) p j h]
    exact T.trace_powers n
  intro r f z
  constructor
  · rintro (_|n) q
    · omega
    have q₀ : 0 < n+1 := by omega
    rw [Nat.succ_sub_succ_eq_sub]
    exact marked_charge (Chart.height a b q₀) (p := p) (h := h) T z (by omega)
  intro i q
  let s := 2*i*(r+1)
  have u : 0 < s := by unfold s; positivity
  have m : s-1+1 = s := Nat.sub_add_cancel u
  have e : (dim s a b 2).val = s-1+1 := (Chart.height a b u).trans m.symm
  exact congrArg Complex.re (tiled_charge e (p := p) (h := h) T z q m)




end YMCS.Marked.XJ.Match
end

/-! ## Block -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- Complementary masks encode a real test in [-1,1] without changing
the time support. -/
structure SignedBlock (r : ℕ) where
  pos : Chart.Probe
  neg : Chart.Probe
  front : block r 2 pos
  back : block r 2 neg
  total : ∀ U, pos.f U + neg.f U = 1

def combineMask (f g : Chart.Probe) (h : ∀ U, f.f U + g.f U ≤ 1) : Chart.Probe where
  f U := f.f U + g.f U
  pos _ := add_nonneg (f.pos _) (g.pos _)
  hi := h
  meas := f.meas.add g.meas

lemma combine_local (a : block r 2 f) (b : block r 2 g) (h : ∀ U, f.f U + g.f U ≤ 1) :
    block r 2 (combineMask f g h) := by
  intro U V e
  simp only [combineMask,a U V e,b U V e]

namespace SignedBlock
variable (X : SignedBlock r) (Y : SignedBlock m)

def value (U : Input) : ℝ := X.pos.f U - X.neg.f U

def op (V : ℕ → Chart.Probe → Mat I) := V r X.pos - V r X.neg

lemma balance (U : Input) :
    (follow r X.pos Y.pos).f U + (follow r X.neg Y.neg).f U +
    ((follow r X.pos Y.neg).f U + (follow r X.neg Y.pos).f U) = 1 := by
  change X.pos.f U * Y.pos.f (later (r+1) U) + X.neg.f U * Y.neg.f (later (r+1) U)
    + (X.pos.f U * Y.neg.f (later (r+1) U) + X.neg.f U * Y.pos.f (later (r+1) U)) = _
  convert congrArg₂ (· * ·) (X.total U) (Y.total (later (r+1) U)) using 1 <;> ring

lemma head (U : Input) :
    (follow r X.pos Y.pos).f U + (follow r X.neg Y.neg).f U ≤ 1 :=
  (le_add_of_nonneg_right (add_nonneg ((follow r X.pos Y.neg).pos U)
    ((follow r X.neg Y.pos).pos U))).trans_eq (X.balance Y U)

lemma tail (U : Input) :
    (follow r X.pos Y.neg).f U + (follow r X.neg Y.pos).f U ≤ 1 :=
  (le_add_of_nonneg_left (add_nonneg ((follow r X.pos Y.pos).pos U)
    ((follow r X.neg Y.neg).pos U))).trans_eq (X.balance Y U)

def append : SignedBlock (r+1+m) where
  pos := combineMask _ _ (X.head Y)
  neg := combineMask _ _ (X.tail Y)
  front := combine_local (follow_block X.front Y.front) (follow_block X.back Y.back) _
  back := combine_local (follow_block X.front Y.back) (follow_block X.back Y.front) _
  total := X.balance Y

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Multiply -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace SignedBlock

variable (X : SignedBlock r) (Y : SignedBlock m)
variable {V : ℕ → Chart.Probe → Mat I} {T : Mat I}

lemma follow_val (U : Input) : (follow r f g).f U = f.f U * g.f (later (r+1) U) := rfl

lemma append_read (U : Input) :
    (X.append Y).value U = X.value U * Y.value (later (r+1) U) := by
  simp only [value,append,combineMask,follow_val]
  ring

lemma append_op (a : AdditiveRead V) (q : Factors V T) :
    (X.append Y).op V = Y.op V * X.op V := by
  simp only [append,op]
  rw [← a _ _ _ _ (show ∀ U, _ = (combineMask _ _ (X.head Y)).f U from fun _ => rfl),
    ← a _ _ _ _ (show ∀ U, _ = (combineMask _ _ (X.tail Y)).f U from fun _ => rfl)]
  rw [q.pair X.front Y.front,q.pair X.back Y.back,q.pair X.front Y.back,q.pair X.back Y.front]
  rw [sub_mul,mul_sub,mul_sub];abel

lemma op_total (a : AdditiveRead V) (q : Factors V T) :
    V r X.pos + V r X.neg = T^(r+1) :=
  (a r X.pos X.neg .empty X.total).trans (q.empty _)

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Parallelogram -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


lemma parallelogram (A B : Mat I) :
    sewn (A-B) 1 = 2 * sewn A 1 + 2 * sewn B 1 - sewn (A+B) 1 := by
  simp only [sewn,pow_one,conjTranspose_sub,conjTranspose_add,Matrix.sub_mul,
    Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.trace_add,Matrix.trace_sub,
    Complex.add_re,Complex.sub_re]
  ring

namespace SignedBlock
variable (X : SignedBlock r)
variable {V : ℕ → Chart.Probe → Mat I} {T : Mat I}

lemma square (a : AdditiveRead V) (q : Factors V T) :
    sewn (X.op V) 1 =
    2 * sewn (V r X.pos) 1 + 2 * sewn (V r X.neg) 1 - sewn (V r .empty) 1 := by
  rw [op,parallelogram,X.op_total a q,q.empty]

def bareSquare (β : ℝ) (l j : ℕ) (u v : ℕ) :=
  let N := dim (2*(r+1)) u v
  2*(rawZ β l j N (expand r 2 1 X.pos)).re +
  2*(rawZ β l j N (expand r 2 1 X.neg)).re -
    (rawZ β l j N (expand r 2 1 .empty)).re

variable {H : Heat} {W : ℕ → Chart.Probe → Mat H.J} {j : ℕ}

lemma square_read (a : AdditiveRead W) (q : JointRead β l j u v H W) :
    sewn (X.op W) 1 = X.bareSquare β l j u v := by
  rw [X.square a q.1,(q.2.2 r X.pos X.front).2 1 one_pos,
    (q.2.2 r X.neg X.back).2 1 one_pos,
    (q.2.2 r .empty (fun _ _ _ => rfl)).2 1 one_pos]
  simp only [bareSquare,mul_one]

lemma bound [Nonempty H.J] (a : AdditiveRead W) (q : JointRead β l j u v H W) :
    ‖X.op W‖^2 ≤ X.bareSquare β l j u v :=
  (sewn_op (X.op W) 1).trans_eq (X.square_read a q)

lemma bound_nn (p : 0 ≤ β) (l j u v : ℕ) :
    0 ≤ X.bareSquare β l j u v := by
  obtain ⟨H,W,a,q⟩ := joint_linear p l j u v
  haveI : Nonempty H.J := heat_nonempty H (by
    simpa only [pow_one,(q.2.1 1 one_pos),Complex.ofReal_re] using
      (show 0 < (H.T^1).trace.re from by
        rw [q.2.1 _ one_pos,Complex.ofReal_re]; exact signed_pos p _ _ _))
  exact (sq_nonneg _).trans (X.bound a q)

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Allowance -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


def factor (β : ℝ) (k : ℤ) (j t u v m : ℕ) :=
  Real.exp ((2:ℝ)*m/t * Real.log (Chart.signedSum β k.natAbs j (dim t u v)))

lemma factor_mul (β : ℝ) (k : ℤ) (j t u v m n : ℕ) :
    factor β k j t u v m * factor β k j t u v n = factor β k j t u v (m+n) := by
  rw [factor,factor,factor,← Real.exp_add,Nat.cast_add]
  congr 1; ring

namespace SignedBlock

/-- Operator norm squared with the extensive scalar free energy removed.
The approximating matrices can change dimension with the polynomial degree. -/
def Allowance (β : ℝ) (k : ℤ) (t u v : ℕ) (X : SignedBlock r) (D : ℝ) :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 D) ∧
    ∀ (j : ℕ) (H : Heat) (V : ℕ → Chart.Probe → Mat H.J),
    Nonempty H.J → AdditiveRead V → JointRead β k.natAbs j u v H V →
      ‖X.op V‖^2 ≤ c j * factor β k j t u v (r+1)

variable {X : SignedBlock r} {Y : SignedBlock m}

lemma Allowance.append (h : Allowance β k t u v X D) (g : Allowance β k t u v Y E) :
    Allowance β k t u v (X.append Y) (D*E) := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨w,y,z⟩ := g
  refine ⟨_,a.mul y,?_⟩
  intro j H V h l p
  haveI := h
  rw [append_op X Y l p.1]
  have x := b j H V h l p
  have q := z j H V h l p
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le (Y.op V) (X.op V)) 2).trans ?_
  rw [mul_pow,mul_comm]
  refine (mul_le_mul x q (sq_nonneg _) ((sq_nonneg _).trans x)).trans_eq ?_
  rw [mul_mul_mul_comm,factor_mul,← Nat.add_assoc (r+1) m 1]

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Orientation -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


def oriented (k : ℤ) (z : ℂ) := if k < 0 then conj z else z

lemma orient_re (k : ℤ) (z : ℂ) : (oriented k z).re = z.re := by
  unfold oriented;split <;> simp

lemma orient_norm (k : ℤ) (z : ℂ) : ‖oriented k z‖ = ‖z‖ := by
  unfold oriented;split <;> simp

lemma orient_sub (k : ℤ) (z w : ℂ) :
    oriented k (z-w) = oriented k z - oriented k w := by
  unfold oriented;split <;> simp

def readProbe (β : ℝ) (k : ℤ) (N : Shape) (f : Chart.Probe) :=
  expectation β k (fun U : Field N => (f.f (input U) : ℂ))

def approximant (β : ℝ) (k : ℤ) (j : ℕ) (N : Shape) (f : Chart.Probe) :=
  rawZ β k.natAbs j N f / (Chart.signedSum β k.natAbs j N : ℂ)

lemma oriented_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) (f : Chart.Probe) :
    Tendsto (fun j => oriented k (approximant β k j N f)) atTop
      (𝓝 (readProbe β k N f)) := by
  have a := (marked_limit p k.natAbs N f).div (signed_limit p k N).ofReal
    (Complex.ofReal_ne_zero.mpr (strict_trace N p k).2.ne')
  unfold readProbe expectation
  rw [(strict_trace N p k).1]
  by_cases g : k < 0
  · have e : (∫ U : Field N, density β k U * (f.f (input U) : ℂ) ∂prior N) =
        conj (∫ U : Field N, density β (k.natAbs:ℤ) U * (f.f (input U) : ℂ) ∂prior N) := by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp only [density,determinant,if_pos g,if_neg (not_lt.mpr (Int.natCast_nonneg k.natAbs)),
        Int.natAbs_natCast,map_mul,map_pow,Complex.conj_ofReal]
      rfl
    rw [e]
    simp only [oriented,if_pos g]
    have v := Complex.continuous_conj.continuousAt.tendsto.comp a
    rw [map_div₀,Complex.conj_ofReal] at v
    exact v
  simp only [oriented,if_neg g]
  rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt g)] at a
  exact a

end YMCS.Marked.XJ.Match
end

/-! ## Double -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace SignedBlock
variable (X : SignedBlock r)

def squareValue (β : ℝ) (k : ℤ) (u v : ℕ) : ℝ :=
  let N := dim (2*(r+1)) u v
  2*(readProbe β k N (expand r 2 1 X.pos)).re +
  2*(readProbe β k N (expand r 2 1 X.neg)).re -
    (readProbe β k N (expand r 2 1 .empty)).re

lemma real_approx (p : 0 ≤ β) (k : ℤ) (N : Shape) (f : Chart.Probe) :
    Tendsto (fun j => (rawZ β k.natAbs j N f).re / Chart.signedSum β k.natAbs j N)
      atTop (𝓝 (readProbe β k N f).re) := by
  have a := Complex.continuous_re.continuousAt.tendsto.comp (oriented_limit p k N f)
  simpa only [Function.comp_def,orient_re,approximant,Complex.div_ofReal_re] using a

theorem square_limit (p : 0 ≤ β) (k : ℤ) (u v : ℕ) :
    Tendsto (fun j => X.bareSquare β k.natAbs j u v /
      Chart.signedSum β k.natAbs j (dim (2*(r+1)) u v)) atTop
      (𝓝 (X.squareValue β k u v)) := by
  let N := dim (2*(r+1)) u v
  have q (f : Chart.Probe) := real_approx p k N (expand r 2 1 f)
  refine ((((q X.pos).const_mul 2).add ((q X.neg).const_mul 2)).sub (q .empty)).congr fun j => ?_
  dsimp only [N,bareSquare]
  ring

lemma square_nonneg (p : 0 ≤ β) (k : ℤ) (u v : ℕ) :
    0 ≤ X.squareValue β k u v :=
  ge_of_tendsto (X.square_limit p k u v)
    (Eventually.of_forall fun _ => div_nonneg (X.bound_nn p ..) (signed_pos p ..).le)

theorem charge (p : 0 ≤ β) (k : ℤ) (t u v : ℕ) :
    Allowance β k t u v X
      (X.squareValue β k u v * Real.exp (penalty β k t (2*(r+1)) u v)) := by
  have h := (X.square_limit p k u v).mul (penalty_limit p k t (2*(r+1)) u v).rexp
  refine ⟨_,h,?_⟩
  intro j H V g a q
  refine (X.bound a q).trans_eq ?_
  have s := signed_pos p k.natAbs j (dim (2*(r+1)) u v)
  simp only [resizeLog,Real.exp_sub,Real.exp_log s,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one,factor]
  field_simp

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Scalar -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {X Y B C : ℝ}

lemma remove_bulk (x : 0 < X) (y : 0 < Y) (h : t = r+1+s) (g : 0 < s) (B : ℝ) :
    B * Real.exp ((2:ℝ)*↑(r+1:ℕ)/t*Real.log X) * Y^2 / X^2 =
      B * Real.exp (2 * (Real.log Y - (s:ℝ)/t * Real.log X)) := by
  have v : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have z : 2 * (Real.log Y - (s:ℝ)/t * Real.log X) =
      (2:ℝ)*↑(r+1:ℕ)/t*Real.log X + (Real.log Y + Real.log Y) -
        (Real.log X + Real.log X) := by
    have f : (t:ℝ) = (r+1:ℕ) + (s:ℝ) := by exact_mod_cast h
    field_simp
    rw [f]
    ring
  rw [z,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log x,Real.exp_log y]
  ring

namespace SignedBlock

variable (X : SignedBlock r) {j : ℕ} {H : Heat} {V : ℕ → Chart.Probe → Mat H.J}

lemma single_raw (p : JointRead β k.natAbs j u v H V) (l : t = r+1+s) (g : 0 < s) :
    (X.op V * H.T^s).trace =
    rawZ β k.natAbs j (dim t u v) X.pos - rawZ β k.natAbs j (dim t u v) X.neg := by
  rw [op,Matrix.sub_mul,Matrix.trace_sub,
    ← (p.2.2 r X.pos X.front).1 t (by omega),
    ← (p.2.2 r X.neg X.back).1 t (by omega),show t-(r+1)=s by omega]

theorem polynomial (b : 0 ≤ β) (p : JointRead β k.natAbs j u v H V)
    (l : t = r+1+s) (g : 0 < s) (z : ‖X.op V‖^2 ≤ C * factor β k j t u v (r+1)) :
    ‖approximant β k j (dim t u v) X.pos - approximant β k j (dim t u v) X.neg‖^2 ≤
      C * Real.exp (2*resizeLog (Chart.signedSum β k.natAbs j) t s u v) := by
  have w := signed_pos b k.natAbs j (dim t u v)
  have y := signed_pos b k.natAbs j (dim s u v)
  have a := op_trace (Cut.frame H.positive) (X.op V) s
  rw [p.2.1 s g,Complex.ofReal_re] at a
  rw [approximant,approximant,← sub_div,← X.single_raw p l g,norm_div,Complex.norm_real,
    Real.norm_of_nonneg w.le,div_pow]
  have f := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow] at f
  exact (div_le_div_of_nonneg_right (f.trans (mul_le_mul_of_nonneg_right z (sq_nonneg _)))
    (sq_nonneg _)).trans_eq (remove_bulk w y l g C)

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Trace -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


lemma mask_int (β : ℝ) (k : ℤ) (N : Shape) (f : Chart.Probe) :
    Integrable (fun U : Field N => density β k U * (f.f (input U):ℂ)) (prior N) := by
  refine integ β k (Complex.continuous_ofReal.measurable.comp (query N f).meas) ?_
  intro U
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
  exact f.hi _

namespace SignedBlock
variable (X : SignedBlock r)

def signed (N : Shape) (U : Field N) : ℂ := X.value (input U)

lemma difference (β : ℝ) (k : ℤ) (N : Shape) :
    expectation β k (X.signed N) = readProbe β k N X.pos - readProbe β k N X.neg := by
  simp only [readProbe,expectation,signed,value,Complex.ofReal_sub,mul_sub,
    integral_sub (mask_int β k N X.pos) (mask_int β k N X.neg),sub_div]

variable {X}
theorem Allowance.finish (h : Allowance β k t u v X D)
    (b : 0 ≤ β) (l : t = r+1+s) (g : 0 < s) :
    ‖expectation β k (X.signed (dim t u v))‖^2 ≤ D * Real.exp (2 * penalty β k t s u v) := by
  obtain ⟨c,f,p⟩ := h
  rw [difference]
  have y := (oriented_limit b k (dim t u v) X.pos).sub (oriented_limit b k (dim t u v) X.neg)
  have z := f.mul ((penalty_limit b k t s u v).const_mul 2).rexp
  refine le_of_tendsto_of_tendsto (y.norm.pow 2) z (Eventually.of_forall fun j => ?_)
  obtain ⟨H,W,a,q⟩ := joint_linear b k.natAbs j u v
  have g₀ : 0 < H.T.trace.re := by
    have e := q.2.1 1 one_pos
    rw [pow_one] at e
    rw [e,Complex.ofReal_re]
    exact signed_pos b _ _ _
  dsimp only
  rw [← orient_sub,orient_norm]
  exact X.polynomial b q l g (p _ _ _ (heat_nonempty H g₀) a q)

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Reflect -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace SignedBlock
variable (X : SignedBlock r)

lemma product_flip (e : (N 2).val = 2*(r+1)) (U : Field N) :
    X.signed N U * conj (X.signed N (reflectField U)) =
      2*((expand r 2 1 X.pos).f (input U):ℂ) + 2*((expand r 2 1 X.neg).f (input U):ℂ)
        - ((expand r 2 1 .empty).f (input U):ℂ) := by
  have a (V : Input) : X.neg.f V = 1-X.pos.f V := by linarith [X.total V]
  rw [signed,signed,Complex.conj_ofReal,expand_one e X.front,expand_one e X.back,
    expand_one e (f:=.empty) (fun _ _ _ => rfl)]
  simp only [value,a,Mask.empty,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

lemma linearity (β : ℝ) (k : ℤ) (N : Shape) (f g h : Chart.Probe) :
    expectation β k (fun U : Field N => 2*(f.f (input U):ℂ) + 2*(g.f (input U):ℂ)
      - (h.f (input U):ℂ)) =
    2*readProbe β k N f + 2*readProbe β k N g - readProbe β k N h := by
  have z (f : Chart.Probe) := (mask_int β k N f).const_mul (2:ℂ)
  simp only [readProbe,expectation,mul_sub,mul_add,mul_left_comm (density β k _) (2:ℂ)]
  have ab : Integrable (fun U => 2 * (density β k U * (f.f (input U):ℂ)) +
      2 * (density β k U * (g.f (input U):ℂ))) (prior N) := (z f).add (z g)
  rw [integral_sub ab (mask_int β k N h),integral_add (z f) (z g),
    integral_const_mul,integral_const_mul]
  ring

theorem square_eq (β : ℝ) (k : ℤ) (u v : ℕ) :
    X.squareValue β k u v =
    (innerRP β k (X.signed (dim (2*(r+1)) u v)) (X.signed (dim (2*(r+1)) u v))).re := by
  have e : (dim (2*(r+1)) u v 2).val = 2*(r+1) := Chart.height u v (by omega)
  simp only [innerRP,X.product_flip e,linearity,Complex.sub_re,Complex.add_re,squareValue,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]

end SignedBlock

end YMCS.Marked.XJ.Match
end

/-! ## Paid -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- A bound on a time interval at time circumference t and spatial
periods u,v. The interval contains exactly w links per time line. -/
def Paid (β : ℝ) (k : ℤ) (t u v w : ℕ) (F : Input → ℂ) (D : ℝ) :=
  ∃ (r : ℕ) (X : SignedBlock r) (c : ℂ) (B : ℝ),
    w = r+1 ∧ (∀ U, F U = c * X.value U) ∧ SignedBlock.Allowance β k t u v X B ∧
    0 ≤ B ∧ ‖c‖^2 * B ≤ D

def thenRead (m : ℕ) (F G : Input → ℂ) (U : Input) := F U * G (later m U)

namespace Paid
variable {F G : Input → ℂ}

lemma nonneg (h : Paid β k t u v m F D) : 0 ≤ D := by
  obtain ⟨_,_,_,_,_,_,_,b,f⟩ := h
  exact (mul_nonneg (sq_nonneg _) b).trans f

lemma enlarge (h : Paid β k t u v m F D) (p : D ≤ E) :
    Paid β k t u v m F E := by
  obtain ⟨r,X,c,B,s,z,a,b,f⟩ := h
  exact ⟨r,X,c,B,s,z,a,b,f.trans p⟩

theorem append (h : Paid β k t u v m F D) (g : Paid β k t u v n G E) :
    Paid β k t u v (m+n) (thenRead m F G) (D*E) := by
  obtain ⟨r,X,c,B,rfl,x,a,b,f⟩ := h
  obtain ⟨s,Y,d,C,rfl,y,z,l,w⟩ := g
  refine ⟨_,X.append Y,c*d,B*C,by omega,?_,a.append z,mul_nonneg b l,?_⟩
  · intro U
    rw [thenRead,x,y,SignedBlock.append_read,Complex.ofReal_mul]
    ring
  rw [norm_mul,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul f w (by positivity) (by exact le_trans (by positivity) f)

theorem finish (h : Paid β k t u v m F D) (b : 0 ≤ β) (l : t = m+s) (g : 0 < s) :
    ‖expectation β k (fun U : Field (dim t u v) => F (input U))‖^2 ≤
      D * Real.exp (2 * penalty β k t s u v) := by
  obtain ⟨r,X,c,B,rfl,x,a,_,f⟩ := h
  simp only [x,expect_factor,norm_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_left (a.finish b l g) (sq_nonneg ‖c‖)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right f (Real.exp_pos _).le)

end Paid

end YMCS.Marked.XJ.Match
end

/-! ## StripTest -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- The support condition places the time links entirely inside the strip. -/
structure StripTest (r : ℕ) (F : Input → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  real : ∀ U, conj (F U) = F U
  bound : ∀ U, ‖F U‖ ≤ M
  meas : Measurable F
  support : ∀ U V : Input, (∀ (x : Index) (i : Axis), x 2 ≤ r → (i = 2 → x 2 < r) →
    U (x,i) = V (x,i)) → F U = F V

namespace StripTest
variable {F : Input → ℂ} {M : ℝ} (h : StripTest r F M)
include h
lemma limits (U : Input) : -1 ≤ (F U).re/M ∧ (F U).re/M ≤ 1 := by
  have b := abs_le.mp ((Complex.abs_re_le_norm _).trans (h.bound U))
  rw [le_div_iff₀ h.pos,div_le_one h.pos,neg_one_mul]
  exact b

def encode : SignedBlock r where
  pos := {
    f := fun U => (1+(F U).re/M)/2
    pos := fun U => by linarith [h.limits U]
    hi := fun U => by linarith [h.limits U]
    meas := (measurable_const.add ((Complex.continuous_re.measurable.comp
      h.meas).div_const _)).div_const _ }
  neg := {
    f := fun U => (1-(F U).re/M)/2
    pos := fun U => by linarith [h.limits U]
    hi := fun U => by linarith [h.limits U]
    meas := (measurable_const.sub ((Complex.continuous_re.measurable.comp
      h.meas).div_const _)).div_const _ }
  front U V g := by simp only [h.support U V g]
  back U V g := by simp only [h.support U V g]
  total U := by dsimp;ring

lemma recover (U : Input) : F U = (M:ℂ)*h.encode.value U := by
  have a := congrArg Complex.im (h.real U)
  rw [Complex.conj_im] at a
  have b : ((F U).re:ℂ) = F U := Complex.ext rfl (by rw [Complex.ofReal_im];linarith)
  have y : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  simp only [encode,SignedBlock.value]
  push_cast
  rw [b]
  field_simp
  ring

end StripTest

end YMCS.Marked.XJ.Match
end

/-! ## BoundStrip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


def pullTest (N : Shape) (F : Input → ℂ) (U : Field N) := F (input U)

namespace StripTest
variable {F : Input → ℂ} {M : ℝ} (h : StripTest r F M)
include h

lemma square (b : 0 ≤ β) (k : ℤ) (u v : ℕ) :
    normRP β k (pullTest (dim (2*(r+1)) u v) F)^2 =
      ‖(M:ℂ)‖^2 * h.encode.squareValue β k u v := by
  let N := dim (2*(r+1)) u v
  have g : pullTest N F = fun U => (M:ℂ) * h.encode.signed N U := by
    funext U
    exact h.recover _
  rw [g,normRP_mul,mul_pow,normRP,← SignedBlock.square_eq]
  rw [Real.sq_sqrt (h.encode.square_nonneg b ..)]

theorem paid (b : 0 ≤ β) (k : ℤ) (t u v : ℕ) :
    Paid β k t u v (r+1) F
      (normRP β k (pullTest (dim (2*(r+1)) u v) F)^2 *
        Real.exp (penalty β k t (2*(r+1)) u v)) := by
  refine ⟨r,h.encode,M,_,rfl,h.recover,h.encode.charge b k t u v,
    mul_nonneg (h.encode.square_nonneg b ..) (Real.exp_pos _).le,?_⟩
  rw [h.square b,mul_assoc]

end StripTest

end YMCS.Marked.XJ.Match
end

/-! ## Blank -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


def noneProbe : Chart.Probe where
  f _ := 0
  meas := measurable_const
  pos _ := le_rfl
  hi _ := zero_le_one

def emptyBlock (r : ℕ) : SignedBlock r where
  pos := .empty
  neg := noneProbe
  front _ _ _ := rfl
  back _ _ _ := rfl
  total _ := add_zero _

lemma vacuum_op {V : ℕ → Chart.Probe → Mat I} {T : Mat I}
    (a : AdditiveRead V) (q : Factors V T) (r : ℕ) :
    (emptyBlock r).op V = T^(r+1) := by
  have b : V r noneProbe = 0 := by
    have c := a r noneProbe noneProbe noneProbe (fun _ => zero_add _)
    exact add_left_cancel (c.trans (add_zero _).symm)
  simp only [SignedBlock.op,emptyBlock,b,sub_zero,q.empty]

lemma blank_factor {x z : ℝ} (f : 0 ≤ x) (b : 0 < z) (v : 0 < t)
    (h : x^t ≤ z) (m : ℕ) :
    (x^m)^2 ≤ Real.exp ((2:ℝ)*m/t*Real.log z) := by
  apply le_of_pow_le_pow_left₀ v.ne' (Real.exp_pos _).le
  have y : (t:ℝ) ≠ 0 := by positivity
  rw [← Real.exp_nat_mul,show (t:ℝ) * (2*m/t*Real.log z) = ((m*2:ℕ):ℝ)*Real.log z by
    push_cast;field_simp]
  rw [Real.exp_nat_mul,Real.exp_log b,← pow_mul,← pow_mul,← Nat.mul_assoc,mul_comm (m*2),pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg f _) h _

theorem Paid.blank (b : 0 ≤ β) (g : 0 < t) (h : 0 < m) (k : ℤ) (u v : ℕ) :
    Paid β k t u v m (fun _ => 1) 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  refine ⟨r,emptyBlock r,1,1,rfl,by simp [emptyBlock,SignedBlock.value,noneProbe,Mask.empty],
    ?_,zero_le_one,by simp⟩
  refine ⟨_,tendsto_const_nhds,?_⟩
  intro j H V i a q
  have z := trace_power (Cut.frame H.positive) t
  rw [q.2.1 _ g,Complex.ofReal_re] at z
  rw [vacuum_op a q.1,one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le _ _) 2).trans
    (blank_factor (norm_nonneg _) (signed_pos b _ _ _) g z _)

end YMCS.Marked.XJ.Match
end

/-! ## Packing -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace Paid
variable {F : Input → ℂ}

lemma pad (b : 0 ≤ β) (g : 0 < t) (p : Paid β k t u v m F D) (l : m ≤ n) :
    Paid β k t u v n F D := by
  rcases l.eq_or_lt with rfl|j
  · exact p
  have e := p.append (blank b g (by omega : 0 < n-m) k u v)
  have x : thenRead m F (fun _ => 1) = F := by funext U; exact mul_one _
  rwa [Nat.add_sub_of_le l,x,mul_one] at e

end Paid

variable {ι : Type}

def Ordered (S : Finset ι) (z w : ι → ℕ) (m : ℕ) :=
  (∀ j ∈ S, 0 < z j ∧ z j + w j ≤ m) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → z i ≤ z j → z i + w i ≤ z j)

def stringTest (S : Finset ι) (z : ι → ℕ) (F : ι → Input → ℂ) (U : Input) :=
  ∏ i ∈ S, F i (later (z i) U)

/-- Arbitrary disjoint occupied intervals. Interior empty gaps have
operator cost one even when their lengths vary with the lattice. -/
theorem arrange (b : 0 ≤ β) (g : 0 < t) (S : Finset ι) (z w : ι → ℕ)
    (F : ι → Input → ℂ) (K : ι → ℝ) (p : ∀ j ∈ S, Paid β k t u v (w j) (F j) (K j))
    (l : 0 < m) (d : Ordered S z w m) :
    Paid β k t u v m (stringTest S z F) (∏ j ∈ S, K j) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|f
    · rw [show stringTest ∅ z F = fun _ => 1 by funext U; exact Finset.prod_empty,Finset.prod_empty]
      exact Paid.blank b g l k u v
    obtain ⟨j,h,r⟩ := exists_max_image S z f
    have y : Ordered (S.erase j) z w (z j) := by
      constructor
      · intro i e
        obtain ⟨a,c⟩ := mem_erase.mp e
        exact ⟨(d.1 i c).1,d.2 i c j h a (r i c)⟩
      intro i c l f
      exact d.2 i (mem_of_mem_erase c) l (mem_of_mem_erase f)
    have a := ih (S.erase j) (erase_ssubset h) (fun i c => p i (mem_of_mem_erase c))
      (d.1 j h).1 y
    have v := ((a.append (p j h)).pad b g (d.1 j h).2)
    rw [prod_erase_mul _ _ h] at v
    have x : thenRead (z j) (stringTest (S.erase j) z F) (F j) = stringTest S z F := by
      funext U
      exact prod_erase_mul _ (fun i => F i (later (z i) U)) h
    rw [x] at v
    exact v

end YMCS.Marked.XJ.Match
end

/-! ## String -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {F : ι → Input → ℂ} {z w : ι → ℕ} {M : ι → ℝ}

def doubleShape (w u v : ℕ) := dim (2*w) u v

def stripSquare (β : ℝ) (k : ℤ) (w u v : ℕ) (F : Input → ℂ) :=
  normRP β k (pullTest (doubleShape w u v) F)^2

variable {S : Finset ι}

/-- An exact bound on arbitrary real insertions in separated strips.
The source torus need not have an even number of time links. -/
theorem string_bound (b : 0 ≤ β) (k : ℤ) (u v : ℕ)
    (g : ∀ j ∈ S, StripTest (w j) (F j) (M j)) (l : 0 < m) (q : 0 < s) (y : t = m+s)
    (h : Ordered S z (fun j => w j + 1) m) :
    ‖expectation β k (pullTest (dim t u v) (stringTest S z F))‖^2 ≤
      (∏ j ∈ S, (stripSquare β k (w j+1) u v (F j) *
        Real.exp (penalty β k t (2*(w j+1)) u v))) *
          Real.exp (2*penalty β k t s u v) := by
  exact (arrange b (by omega : 0 < t) S z _ F _
    (fun j f => (g j f).paid b k t u v) l h).finish b y q

theorem equal_bound (b : 0 ≤ β) (k : ℤ) (u v : ℕ)
    (g : ∀ j ∈ S, StripTest r (F j) (M j)) (l : 0 < m) (q : 0 < s) (y : t = m+s)
    (h : Ordered S z (fun _ => r+1) m)
    (a : ∀ j ∈ S, stripSquare β k (r+1) u v (F j) ≤ D) :
    ‖expectation β k (pullTest (dim t u v) (stringTest S z F))‖^2 ≤
      (D * Real.exp (penalty β k t (2*(r+1)) u v)) ^ S.card *
        Real.exp (2 * penalty β k t s u v) := by
  refine (string_bound (w:=fun _ => r) b k u v g l q y h).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [← Finset.prod_const]
  exact prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    fun j f => mul_le_mul_of_nonneg_right (a j f) (Real.exp_pos _).le

end YMCS.Marked.XJ.Match
end

/-! ## Carried -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


def localTest (β : ℝ) (i : Signal N) (a : Index) (U : Input) :=
  reading β (pivot N) i (unpack (Unpaired.travel a U))

lemma local_test (w : Wide N) (b : 0 < β) (i : Signal N) {a : Index} (h : a 2+7 ≤ r) :
    StripTest r (localTest β i a) (16*β) := by
  have d := (i.heat w).1
  refine ⟨by positivity,fun _ => real_reading ..,fun U => ?_,?_,?_⟩
  · rw [localTest,reading,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg b.le]
    have x : ‖(16:ℂ)‖ = 16 := by norm_num
    rw [x]
    exact mul_le_of_le_one_right (by positivity) (d.small _)
  · exact (reading_cont ..).measurable.comp (unpack_meas.comp
      (show Measurable (Unpaired.travel a) by unfold Unpaired.travel;fun_prop))
  intro U V g
  unfold localTest reading
  congr 1
  apply d.localize
  intro x j t
  have u := t 2
  refine g (a + fun l => (x l).val) j ?_ ?_ <;> simp only [Pi.add_apply] <;> omega

lemma travel_input (a : Index) (U : Field N) :
    Unpaired.travel a (input U) = input (slide (LocalPhase.node N a) U) := by
  funext z
  simp only [Unpaired.travel,input,slide,addr,Pi.add_apply,Nat.cast_add]
  congr 2
  funext j
  rw [add_comm]
  rfl

lemma later_travel (s : ℕ) (a : Index) (U : Input) :
    Unpaired.travel a (Unpaired.later s U) = Unpaired.travel (Unpaired.advance s a) U := by
  funext z
  have w : Unpaired.advance s (a + z.1) = Unpaired.advance s a + z.1 := by
    funext j
    simp only [Unpaired.advance,Pi.add_apply]
    split <;> omega
  simp only [Unpaired.travel,Unpaired.later,w]

lemma local_pull (β : ℝ) (i : Signal N) (a : Index) :
    pullTest N (localTest β i a) = reading β (pivot N + LocalPhase.node N a) i := by
  funext U
  rw [pullTest,localTest,travel_input,unpack_input,shifted_reading]

end YMCS.Marked.XJ.Match
end

/-! ## Local -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {M : Shape}

lemma inner_unpack (w : Wide N) (U : Input) :
    Unpaired.inner (input (unpack (N:=N) U)) = Unpaired.inner U := by
  funext z
  unfold Unpaired.inner input unpack
  congr 2
  funext j
  exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (z.1.2 j).isLt (w j))

/-- A signal defined by the same stencil on every lattice. -/
structure StencilSignal where
  get : ∀ N, Signal N
  fixed : ∀ (N M : Shape), Wide N → Wide M → ∀ U : Field M,
    (get N).bare (pivot N) (unpack (input U)) = (get M).bare (pivot M) U

lemma same_blades (w : Wide N) (v : Wide M) (U : Field M) (j : Axis) (z : Corners) :
    blades (unpack (input U)) (pivot N) j z = blades U (pivot M) j z := by
  rw [tile_blade w,tile_blade v,inner_unpack w]

def Hfamily (p : i ≠ 2) : StencilSignal where
  get N := hSignal N p
  fixed N M w v U := by
    have f : fan (unpack (input U)) (pivot N) i = fan U (pivot M) i := by
      funext z
      rcases z with ⟨_|_,t⟩ <;> simp only [fan_next,fan_prev,same_blades w v]
    simp only [hSignal,mark,force,f,funext (same_blades w v U i)]

def Yfamily (p : Label) (l : parity 2 p = -1) : StencilSignal where
  get N := ySignal N p l
  fixed N M w v U := by
    have y := on_field w (unpack (input U)) 1 p
    rw [Unpaired.inserted,inner_unpack w] at y
    have a := y.symm.trans (on_field v U 1 p)
    simp only [ySignal,baseY,a]

def addressed (N : Shape) (s : ℕ) (a : Index) :=
  pivot N + LocalPhase.node N (Unpaired.advance s a)

theorem placed_reading (w : Wide N) (v : Wide M) (β : ℝ) (J : StencilSignal)
    (s : ℕ) (a : Index) (U : Field M) :
    localTest β (J.get N) a (Unpaired.later s (input U)) =
    reading β (addressed M s a) (J.get M) U := by
  rw [localTest,later_travel,travel_input,addressed,← shifted_reading]
  rw [reading,reading,J.fixed _ _ w v]

end YMCS.Marked.XJ.Match
end

/-! ## Slot -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- Each mark is three links from the start of its seven-wide tile. -/
def width (d : ℕ) := 2*d+8+1
def paired (d u v : ℕ) := doubleShape (width d) u v

lemma seated {a : Index} (e : a 2 = d) (q : (N 2).val = 2*width d) :
    LinkRP.margin (2*d+8) d (pivot N + LocalPhase.node N a) := by
  have g : (pivot N + LocalPhase.node N a) 2 = ((3+d:ℕ) : ZMod (N 2).val) := by
    simp only [Pi.add_apply,pivot,LocalPhase.node,e,Nat.cast_add,Nat.cast_ofNat]
  unfold LinkRP.margin
  rw [g,ZMod.val_natCast_of_lt (by unfold width at q;omega)]
  omega

lemma paired_time (d u v : ℕ) : (paired d u v 2).val = 2*width d :=
  Chart.height u v (by unfold width; omega : 0 < 2*width d)

lemma paired_panel (d u v : ℕ) :
    (paired d u v 2).val = Plane.gap (2*d+7) 0 := by
  rw [paired_time]; unfold Plane.gap Plane.panelWidth width;omega

variable {ι : Type} {K : ℝ}
def rawWord (β : ℝ) (S : Finset ι) (x : ι → Site N) (J : ι → StencilSignal) (U : Field N) :=
  ∏ j ∈ S, reading β (x j) ((J j).get N) U

theorem packed_bound (b : 0 < β) (big : Wide N) (shape : dim t u v = N)
    (w : Wide (paired d u v)) (k : ℤ)
    (est : ∀ y : Site (paired d u v), LinkRP.margin (2*d+8) d y →
      ∀ i : Signal (paired d u v), normRP β k (reading β y i)^2 ≤ D)
    (l : 0 < m) (q : 0 < s) (y : t = m+s)
    (S : Finset ι) (z : ι → ℕ) (a : ι → Index) (J : ι → StencilSignal)
    (h : Ordered S z (fun _ => width d) m) (p : ∀ j ∈ S, a j 2 = d) :
    ‖expectation β k (rawWord β S (fun j => addressed N (z j) (a j)) J)‖^2 ≤
      (D * Real.exp (penalty β k t (2*width d) u v)) ^ S.card *
        Real.exp (2 * penalty β k t s u v) := by
  subst N
  let F (j : ι) := localTest β ((J j).get (paired d u v)) (a j)
  have g (j : ι) (e : j ∈ S) : StripTest (2*d+8) (F j) (16*β) :=
    local_test w b _ (by rw [p j e];omega)
  have x (j : ι) (e : j ∈ S) : stripSquare β k (width d) u v (F j) ≤ D := by
    change normRP β k (pullTest (paired d u v) (F j))^2 ≤ D
    unfold F
    rw [local_pull]
    exact est _ (seated (p j e) (paired_time d u v)) _
  have c := equal_bound b.le k u v (M:=fun _ => 16*β) g l q y h x
  have eq : pullTest (dim t u v) (stringTest S z F) =
      rawWord β S (fun j => addressed _ (z j) (a j)) J := by
    funext U
    exact prod_congr rfl fun j _ => placed_reading w big β (J j) (z j) (a j) U
  rw [eq] at c
  exact c

end YMCS.Marked.XJ.Match
end

/-! ## PhysicalArms -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}

open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ρ : ℝ} {q : ℕ}
def doubleArm (L : Period) (p : 0 < ρ) :
    Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) where
  len w := 2 * width (blocks ρ w)
  big w := by unfold width; omega
  size := 4*ρ
  pos := by positivity
  reaches := by
    have a := ((block_length (r:=id) (spacing L) p).const_mul 4).add
      ((spacing L).mul_const 18)
    rw [zero_mul,add_zero] at a
    refine a.congr fun w => ?_
    simp only [id_eq,width,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

lemma block_inside (w : Mesh 1) (ρ : ℝ) :
    ρ ≤ (blocks ρ w:ℝ)*w.a := by
  rw [← div_le_iff₀ w.pos,Shell.blocks,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

lemma pressure_bounds (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      Real.exp (penalty (beta 1 w.a) k (lengthT w) (2*width (blocks ρ w)) (lengthA w) (lengthB w)) ≤ P ∧
      Real.exp (2 * penalty (beta 1 w.a) k (lengthT w) (2*blocks ρ w) (lengthA w) (lengthB w)) ≤ Q := by
  let S := physicalArm h 2
  let A := physicalArm h 0
  let B := physicalArm h 1
  obtain ⟨x,f⟩ := arm_limit S (doubleArm L p) A B (spacing L) k
  obtain ⟨y,g⟩ := arm_limit S (commonArm 0 L p) A B (spacing L) k
  refine ⟨Real.exp (x+1),Real.exp (2*(y+1)),(Real.exp_pos _).le,(Real.exp_pos _).le,?_⟩
  filter_upwards [f.eventually (gt_mem_nhds (by linarith : x < x+1)),
    g.eventually (gt_mem_nhds (by linarith : y < y+1))] with w a b
  refine ⟨Real.exp_le_exp.mpr a.le,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2))⟩
  simp only [commonArm,Chart.span,zero_add,mul_one] at b
  exact b.le

def shortShape (ρ : ℝ) (w : Mesh 1) := paired (blocks ρ w) (lengthA w) (lengthB w)

end YMCS.Marked.XJ.Match
end

/-! ## Costs -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ρ : ℝ} {q : ℕ}

structure Costs (w : Mesh 1) (k : ℤ) (ρ D P Q : ℝ) : Prop where
  full : Wide w.sides
  short : Wide (shortShape ρ w)
  gain : 0 ≤ D
  one : ∀ y : Site (shortShape ρ w), LinkRP.margin (2*blocks ρ w+8) (blocks ρ w) y →
    ∀ i : Signal (shortShape ρ w), normRP (beta 1 w.a) k (reading (beta 1 w.a) y i)^2 ≤ D
  price : Real.exp (penalty (beta 1 w.a) k (lengthT w) (2*width (blocks ρ w)) (lengthA w) (lengthB w)) ≤ P
  blank : Real.exp (2 * penalty (beta 1 w.a) k (lengthT w) (2*blocks ρ w) (lengthA w) (lengthB w)) ≤ Q

theorem costs (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (y : 1 ≤ q) :
    ∃ K P Q : ℝ, 0 ≤ K ∧ 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      Costs w k ρ (K*w.a^powerGain q) P Q := by
  obtain ⟨P,Q,b,c,f⟩ := pressure_bounds k h p
  let U := doubleArm L p
  let A := physicalArm h 0
  let B := physicalArm h 1
  have x := rect_limit U A B (spacing L)
  have z := rect_pos U A B
  obtain ⟨K,a,g⟩ := odd_amplitude k z p y
  refine ⟨K,P,Q,a,b,c,?_⟩
  filter_upwards [wide_eventually h,x.eventually (wide_eventually z),x.eventually g,f]
    with w h₀ h₁ u t
  have w₀ := w.pos
  refine ⟨h₀,h₁,by positivity,?_,t.1,t.2⟩
  exact u _ _ (paired_panel (blocks ρ w) (lengthA w) (lengthB w)) (block_inside w ρ)

end YMCS.Marked.XJ.Match
end

/-! ## Room -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {x : ι → Site N}

def clockLabel (x : Site N) := (x 2).val

def offsets (d : ℕ) (x : Site N) : Index :=
  fun j => if j = 2 then d else ((x-pivot N) j).val

def startAt (d : ℕ) (x : Site N) := clockLabel x - (d+3)

lemma start_read (d : ℕ) (x : Site N) (h : d+3 ≤ clockLabel x) :
    addressed N (startAt d x) (offsets d x) = x := by
  funext j
  by_cases y : j = 2
  · subst j
    have z : 3 + (startAt d x + d) = clockLabel x := by unfold startAt;omega
    have w := congrArg (Nat.cast : ℕ → ZMod (N 2).val) z
    simp only [clockLabel,Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_zmod_val] at w
    simpa only [addressed,Pi.add_apply,pivot,LocalPhase.node,Unpaired.advance,if_true,offsets,
      Nat.cast_add] using w
  simp only [addressed,Pi.add_apply,LocalPhase.node,Unpaired.advance,if_neg y,offsets,
    Pi.sub_apply,ZMod.natCast_zmod_val,add_sub_cancel]

def Spaced (d : ℕ) (S : Finset ι) (x : ι → Site N) :=
  (∀ j ∈ S, d+4 ≤ clockLabel (x j) ∧ clockLabel (x j) + (3*d+6) ≤ (N 2).val) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → clockLabel (x i) ≤ clockLabel (x j) →
    clockLabel (x i) + width d ≤ clockLabel (x j))

lemma Spaced.order (a : Spaced d S x) :
    Ordered S (fun j => startAt d (x j)) (fun _ => width d) ((N 2).val-2*d) := by
  constructor
  · intro j f
    obtain ⟨u,v⟩ := a.1 _ f
    dsimp only [startAt,width]
    omega
  intro i f j g h z
  obtain ⟨u,v⟩ := a.1 _ f
  obtain ⟨p,q⟩ := a.1 _ g
  dsimp only [startAt] at z ⊢
  exact (by have := a.2 i f j g h (by omega);omega)

end YMCS.Marked.XJ.Match
end

/-! ## Placed -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {ρ P Q : ℝ} {w : Mesh 1}

lemma Costs.placed (c : Costs w k ρ D P Q) {x : ι → Site w.sides}
    (a : Spaced (blocks ρ w) S x) (o : S.Nonempty) (J : ι → StencilSignal) :
    ‖expectation (beta 1 w.a) k (rawWord (beta 1 w.a) S x J)‖^2 ≤ (D*P)^S.card * Q := by
  let d := blocks ρ w
  have hd : 0 < d := blocks_pos ρ w
  obtain ⟨i,l⟩ := o
  have z := a.1 i l
  have j : 2*d < lengthT w := by unfold lengthT; unfold d; omega
  have g := packed_bound (beta_pos w) c.full (identity_dim w.sides) c.short k c.one
    (by omega : 0 < lengthT w-2*d) (by omega : 0 < 2*d)
    (Nat.sub_add_cancel j.le).symm S (fun j => startAt d (x j))
    (fun j => offsets d (x j)) J a.order (fun _ _ => if_pos rfl)
  have e : rawWord (beta 1 w.a) S
      (fun i => addressed w.sides (startAt d (x i)) (offsets d (x i))) J =
      rawWord (beta 1 w.a) S x J := by
    funext U
    refine prod_congr rfl fun j v => ?_
    dsimp only
    rw [start_read d (x j) (Nat.le_of_succ_le (a.1 j v).1)]
  rw [e] at g
  have m := c.gain
  have n := le_trans (Real.exp_pos _).le c.price
  exact g.trans (mul_le_mul
    (pow_le_pow_left₀ (mul_nonneg m (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left c.price m) _)
    c.blank (Real.exp_pos _).le (pow_nonneg (mul_nonneg m n) _))

end YMCS.Marked.XJ.Match
end

/-! ## Separation -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {x : ι → Site N}

/-- A buffer on the circle, in both directions. -/
def TimeClear (d : ℕ) (S : Finset ι) (x : ι → Site N) :=
  4*d+10 ≤ (N 2).val ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 4*d+10 ≤ (x i 2 - x j 2).val

lemma TimeClear.spaced (h : TimeClear d S x) (o : S.Nonempty) :
    ∃ v : Site N, Spaced d S (fun i => x i+v) := by
  obtain ⟨j,b⟩ := o
  let v : Site N := clockStep N ((d:ℤ)+4) - x j
  have u := h.1
  have q : (clockStep N ((d:ℤ)+4) 2).val = d+4 := by
    rw [clockStep,Pi.single_eq_same,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ZMod.val_natCast_of_lt (by omega : d+4 < (N 2).val)
  refine ⟨v,?_,?_⟩
  · intro i a
    dsimp only [clockLabel]
    have z : (x i + v) 2 = (x i 2-x j 2) + clockStep N ((d:ℤ)+4) 2 := by
      simp only [v,Pi.add_apply,Pi.sub_apply]
      abel
    rw [z]
    by_cases c : i = j
    · subst i; rw [sub_self,zero_add,q];omega
    have t := h.2 i a j b c
    have t' := h.2 j b i a (Ne.symm c)
    haveI : NeZero (x i 2-x j 2) := ⟨by intro e;rw [e,ZMod.val_zero] at t;omega⟩
    rw [← neg_sub (x i 2),ZMod.val_neg_of_ne_zero] at t'
    rw [ZMod.val_add_of_lt (by omega),q]
    omega
  intro i a k l c e
  dsimp only [clockLabel] at e ⊢
  have y : ((x k+v) 2 - (x i+v) 2).val = (x k 2 - x i 2).val := by
    simp only [Pi.add_apply,add_sub_add_right_eq_sub]
  rw [ZMod.val_sub e] at y
  have t := h.2 k l i a (Ne.symm c)
  unfold width
  omega

end YMCS.Marked.XJ.Match
end

/-! ## Many -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {ρ P Q : ℝ} {w : Mesh 1} {q : ℕ}

lemma raw_slide (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → StencilSignal)
    (v : Site N) :
    expectation β k (rawWord β S x J) =
      expectation β k (rawWord β S (fun i => x i+v) J) := by
  have c : Continuous (rawWord β S x J) :=
    continuous_finsetProd _ (fun _ _ => reading_cont ..)
  rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ c]
  simp only [rawWord,shifted_reading]
  rfl

lemma Costs.separated (c : Costs w k ρ D P Q) {x : ι → Site w.sides}
    (a : TimeClear (blocks ρ w) S x) (o : S.Nonempty) (J : ι → StencilSignal) :
    ‖expectation (beta 1 w.a) k (rawWord (beta 1 w.a) S x J)‖^2 ≤ (D*P)^S.card * Q := by
  obtain ⟨v,g⟩ := a.spaced o
  rw [raw_slide _ k S x J v]
  exact c.placed g o J

/-- Each occupied time strip contributes a power of the mesh, independently
of the spatial sites, the order and the parity of the total time circumference. -/
theorem many_odd (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (a : 1 ≤ q) :
    ∃ K Q : ℝ, 0 ≤ K ∧ 0 ≤ Q ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) (S : Finset ι), S.Nonempty →
      ∀ x : ι → Site w.sides, TimeClear (blocks ρ w) S x →
      ∀ J : ι → StencilSignal,
        ‖expectation (beta 1 w.a) k (rawWord (beta 1 w.a) S x J)‖^2 ≤
          (K * w.a^powerGain q)^S.card * Q := by
  obtain ⟨K,P,Q,y,b,c,g⟩ := costs k h p a
  refine ⟨K*P,Q,mul_nonneg y b,c,?_⟩
  filter_upwards [g] with w z ι S l x t J
  exact (z.separated t l J).trans_eq (by rw [mul_right_comm K])

end YMCS.Marked.XJ.Match
end

/-! ## Expansion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ι : Type} {S : Finset ι}

lemma sum_mean_on (β : ℝ) (k : ℤ) (S : Finset ι) (G : ι → Field N → ℂ)
    (h : ∀ i, Continuous (G i)) :
    ∑ i ∈ S, expectation β k (G i) = expectation β k (fun U => ∑ i ∈ S, G i U) := by
  have g := sum_mean β k (fun i : S => G i) (fun i => h i)
  have w (U : Field N) : ∑ i ∈ S.attach, G i U = ∑ i ∈ S, G i U :=
    Finset.sum_attach S (fun i => G i U)
  simp only [Finset.univ_eq_attach,w] at g
  rw [Finset.sum_attach S (fun i => expectation β k (G i))] at g
  exact g

def shifts (β : ℝ) (k : ℤ) (F : ι → Field N → ℂ) (T : Finset ι) :=
  ∏ i ∈ T, -expectation β k (F i)

def moment (β : ℝ) (k : ℤ) (F : ι → Field N → ℂ) (T : Finset ι) :=
  expectation β k (fun U => ∏ i ∈ T, F i U)

lemma expand_moment (β : ℝ) (k : ℤ) (S : Finset ι) {F : ι → Field N → ℂ}
    (f : ∀ i, Continuous (F i)) :
    moment β k (fun i => center β k (F i)) S =
    ∑ T ∈ S.powerset, shifts β k F (S \ T) * moment β k F T := by
  have c (T : Finset ι) : Continuous
      (fun U => shifts β k F (S \ T) * ∏ i ∈ T, F i U) :=
    continuous_const.mul (continuous_finsetProd _ (fun i _ => f i))
  simp only [moment,← expect_factor]
  rw [sum_mean_on β k S.powerset _ c]
  apply congrArg (expectation β k)
  funext U
  simp only [center,sub_eq_add_neg,prod_add,shifts]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma center_products {F : ι → Field N → ℂ} (f : ∀ i, Continuous (F i)) (y : 0 ≤ D)
    (t : ∀ T ⊆ S, ‖moment β k F T‖ ≤ D^T.card) :
    ‖moment β k (fun i => center β k (F i)) S‖ ≤ (2*D)^S.card := by
  rw [expand_moment β k S f]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=∑ _ ∈ S.powerset, D^S.card) (sum_le_sum ?_) ?_)
  · intro T u
    have h := mem_powerset.mp u
    have a : ‖shifts β k F (S \ T)‖ ≤ D^(S \ T).card := by
      rw [shifts,norm_prod,← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro i v
      have p := t {i} (singleton_subset_iff.mpr (mem_sdiff.mp v).1)
      rw [norm_neg]
      simpa only [moment,prod_singleton,card_singleton,pow_one] using p
    rw [norm_mul,← card_sdiff_add_card_eq_card h,pow_add]
    exact mul_le_mul a (t T h) (norm_nonneg _) (pow_nonneg y _)
  simp [mul_pow]

end YMCS.Marked.XJ.Match
end

/-! ## Centered -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ι : Type} {S : Finset ι} {ρ B C : ℝ} {q : ℕ}

lemma TimeClear.subset {T : Finset ι} {x : ι → Site N} (h : TimeClear d S x) (g : T ⊆ S) :
    TimeClear d T x := ⟨h.1,fun i a j b => h.2 i (g a) j (g b)⟩

def centeredWord (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → StencilSignal) :=
  moment β k (fun i => center β k (reading β (x i) ((J i).get N))) S

lemma uniform_moments (b : 0 ≤ β) (c : 0 ≤ C) (z : 0 ≤ B)
    {F : ι → Field N → ℂ} (S : Finset ι)
    (h : S.Nonempty → ‖moment β k F S‖^2 ≤ B^S.card * C) :
    ‖moment β k F S‖ ≤ Real.sqrt (B*(1+C)) ^ S.card := by
  rcases S.eq_empty_or_nonempty with rfl|a
  · simp only [moment,prod_empty,normalized b k,norm_one,card_empty,pow_zero,le_rfl]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm S.card,pow_mul,Real.sq_sqrt (by positivity),mul_pow]
  exact (h a).trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith) (Finset.card_pos.mpr a).ne')) (by positivity))

/-- Same gain at every order when each insertion is centered by its
actual signed mean on the original torus. -/
theorem centered_odd (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (a : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), TimeClear (blocks ρ w) S x →
      ∀ J : ι → StencilSignal,
        ‖centeredWord (beta 1 w.a) k S x J‖^2 ≤ (C * w.a^powerGain q)^S.card := by
  obtain ⟨K,Q,f,y,z⟩ := many_odd k h p a
  refine ⟨4*K*(1+Q),by positivity,?_⟩
  filter_upwards [z] with w g ι S x m J
  have v := w.pos
  have e : 0 ≤ K * w.a^powerGain q := by positivity
  let F (i : ι) := reading (beta 1 w.a) (x i) ((J i).get w.sides)
  have t (T : Finset ι) (b : T ⊆ S) := uniform_moments (F:=F) (k:=k)
    (beta_pos w).le y e T (fun d => g ι T d x (m.subset b) J)
  have u := center_products (F:=F) (fun _ => reading_cont ..) (by positivity) t
  refine (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq ?_
  rw [← pow_mul,mul_comm S.card,pow_mul,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end YMCS.Marked.XJ.Match
end

/-! ## CrossMask -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {f g : Chart.Probe}
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison

def orderedMask (r : ℕ) (f g : Chart.Probe) : Chart.Probe :=
  f.mul (g.pull (p:=Chart.view r 0 true 2) (Chart.view_cont ..).measurable)

lemma orderedMask_at (e : (N 2).val = 2*(r+1)) (y : block r 2 g) (f : Chart.Probe)
    (U : Field N) :
    (orderedMask r f g).f (input U) = f.f (input U) * g.f (input (reflectField U)) :=
  congrArg (f.f (input U) * ·) (y _ _ (view_flip e U))

variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^l) F} {j : ℕ}

set_option maxHeartbeats 600000 in
lemma cross_charge (e : (N 2).val = n+1) (a : n+1 = 2*(r+1))
    (T : Gate (Plane.model p j h) I) (x : block r 2 f) (y : block r 2 g) :
    trace ((T.value (sides N) (Chart.probe N r g))ᴴ * T.value (sides N) (Chart.probe N r f)) =
      rawZ β l j N (orderedMask r f g) := by
  have d : n = r+1+r := by omega
  rw [← T.reverse_value,← T.join d,T.cyclic]
  apply read_signed e p j h (orderedMask r f g)
  intro U
  have u := Chart.single e x (by omega : r ≤ n) U
  have v := Chart.backward (j:=0) e y (by omega) U
  simp only [mul_zero,zero_add,one_mul] at v
  simp only [concat_eq,match_left,match_right,Gate.reverse,Mask.pull,orderedMask,Mask.mul]
  exact congrArg₂ (· * ·) u v

end YMCS.Marked.XJ.Match
end

/-! ## Reader -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
structure Reader (β : ℝ) (k : ℤ) (j u v : ℕ) where
  H : Heat
  V : ℕ → Chart.Probe → Mat H.J
  exactRead : JointRead β k.natAbs j u v H V
  cross : ∀ r f g, block r 2 f → block r 2 g →
    trace ((V r g)ᴴ * V r f) = rawZ β k.natAbs j (dim (2*(r+1)) u v) (orderedMask r f g)

set_option maxHeartbeats 800000 in
theorem available (p : 0 ≤ β) (k : ℤ) (j a b : ℕ) :
    Nonempty (Reader β k j a b) := by
  let l := k.natAbs
  let D := dim 1 a b
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (Plane.model (N := D) p j h)
  refine ⟨⟨⟨I,u,inferInstance,T.heat (sides D),T.positive⟩,
    (fun r f => T.value (sides D) (Chart.probe D r f)),⟨⟨?_,?_⟩,?_,?_⟩,?_⟩⟩
  · intro m
    exact T.powers m
  · intro m n f g y z
    dsimp only
    rw [follow_probe D y z,T.join]
  · rintro (_|n) q
    · omega
    obtain ⟨z,w,_⟩ := trace_lower p j l (dim (n+1) a b)
    rw [Chart.signedSum,w,Complex.ofReal_re,← w,Plane.charged (Chart.height a b q) p j h]
    exact T.trace_powers n
  · intro r f z
    constructor
    · rintro (_|n) q
      · omega
      have q₀ : 0 < n+1 := by omega
      rw [Nat.succ_sub_succ_eq_sub]
      exact marked_charge (Chart.height a b q₀) (p := p) (h := h) T z (by omega)
    intro i q
    let s := 2*i*(r+1)
    have u : 0 < s := by unfold s; positivity
    have m : s-1+1 = s := Nat.sub_add_cancel u
    have e : (dim s a b 2).val = s-1+1 := (Chart.height a b u).trans m.symm
    exact congrArg Complex.re (tiled_charge e (p := p) (h := h) T z q m)
  intro r f g h₀ h₁
  have v : 0 < 2*(r+1) := by omega
  exact cross_charge (N:=dim (2*(r+1)) a b) (n:=r+1+r) (p:=p) ((Chart.height a b v).trans
    (show 2*(r+1) = (r+1+r)+1 by omega)) (h:=h) (by omega) T h₀ h₁

end YMCS.Marked.XJ.Match
end

/-! ## Device -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- A common matrix representation for real and imaginary parts. -/
abbrev Device := ∀ H : Heat, (V : ℕ → Chart.Probe → Mat H.J) → Factors V H.T → Mat H.J

def register (r : ℕ) (f : Chart.Probe) : Device := fun _ V _ => V r f
def minus (P Q : Device) : Device := fun H V h => P H V h - Q H V h
def multiply (k : ℤ) (c : ℂ) (P : Device) : Device := fun H V h => oriented k c • P H V h
def nextOp (P Q : Device) : Device := fun H V h => Q H V h * P H V h

/-- The adjoint reverses the interval. The complex coefficients already
include the determinant orientation at negative level. -/
inductive Code (k : ℤ) : ℕ → (Input → ℂ) → Device → Prop
  | base (r : ℕ) (f : Chart.Probe) (w : block r 2 f) :
    Code k (r+1) (fun U => f.f U) (register r f)
  | diff {m F G P Q} (a : Code k m F P) (b : Code k m G Q) :
    Code k m (fun U => F U - G U) (minus P Q)
  | scale {m F P} (c : ℂ) (a : Code k m F P) :
    Code k m (fun U => c * F U) (multiply k c P)

namespace Code
variable {F G : Input → ℂ} {P Q : Device}

lemma pos (h : Code k m F P) : 0 < m := by
  induction h with
  | base => omega
  | diff _ _ l _ => exact l
  | scale _ _ l => exact l

lemma from_block (k : ℤ) (X : SignedBlock r) :
    Code k (r+1) (fun U => X.value U) (fun _ V _ => X.op V) := by
  simp only [SignedBlock.value,Complex.ofReal_sub]
  exact (.diff (.base r X.pos X.front) (.base r X.neg X.back))

lemma scale_op (P Q : Device) (c : ℂ) (k : ℤ) :
    nextOp P (multiply k c Q) = multiply k c (nextOp P Q) := by
  funext H V h
  exact Matrix.smul_mul _ _ _

lemma diff_op (P Q R : Device) :
    nextOp P (minus Q R) = minus (nextOp P Q) (nextOp P R) := by
  funext H V h
  exact Matrix.sub_mul _ _ _

end Code

end YMCS.Marked.XJ.Match
end

/-! ## CodeJoin -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace Code
variable {F G : Input → ℂ} {P Q : Device}

lemma base_append (a : block r 2 f) (b : Code k n G Q) :
    Code k (r+1+n) (thenRead (r+1) (fun U => (f.f U:ℂ)) G) (nextOp (register r f) Q) := by
  induction b with
  | base s g b =>
    have h : nextOp (register r f) (register s g) = register (r+1+s) (follow r f g) := by
      funext H V t
      exact (t.pair a b).symm
    have e : thenRead (r+1) (fun U => (f.f U:ℂ)) (fun U => (g.f U:ℂ)) =
        fun U => ((follow r f g).f U:ℂ) := by
      funext U
      rw [thenRead,SignedBlock.follow_val,Complex.ofReal_mul]
    rw [h,e,← Nat.add_assoc]
    exact .base _ _ (follow_block a b)
  | @diff m G B Q R _ _ u v =>
    rw [diff_op]
    convert u.diff v using 1
    funext U
    simp only [thenRead,mul_sub]
  | scale c _ u =>
    rw [scale_op]
    have x := u.scale c
    convert x using 1
    funext U
    simp only [thenRead,mul_left_comm]

lemma append (a : Code k m F P) (b : Code k n G Q) :
    Code k (m+n) (thenRead m F G) (nextOp P Q) := by
  induction a with
  | base _ _ z => exact base_append z b
  | @diff m F B P R _ _ u v =>
    have x : nextOp (minus P R) Q = minus (nextOp P Q) (nextOp R Q) := by
      funext H V t
      exact Matrix.mul_sub _ _ _
    rw [x]
    convert u.diff v using 1
    funext U
    simp only [thenRead,sub_mul]
  | @scale m F P c _ u =>
    have x : nextOp (multiply k c P) Q = multiply k c (nextOp P Q) := by
      funext H V t
      exact Matrix.mul_smul _ _ _
    rw [x]
    convert u.scale c using 1
    funext U
    simp only [thenRead,mul_assoc]

end Code

end YMCS.Marked.XJ.Match
end

/-! ## CodeInt -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


def Tested (β : ℝ) (k : ℤ) (A : Field N → ℂ) :=
  Integrable (fun U => density β k U * A U) (prior N)

namespace Tested
variable {A B : Field N → ℂ}

lemma sub (a : Tested β k A) (b : Tested β k B) : Tested β k (fun U => A U-B U) := by
  unfold Tested at *
  simp only [mul_sub];exact a.sub b

lemma scale (a : Tested β k A) (z : ℂ) : Tested β k (fun U => z*A U) := by
  unfold Tested at *
  simp only [mul_left_comm (density β k _) z]
  exact a.const_mul z

lemma subtract (a : Tested β k A) (b : Tested β k B) :
    expectation β k (fun U => A U-B U) = expectation β k A - expectation β k B := by
  unfold Tested at *
  simp only [expectation,mul_sub,integral_sub a b,sub_div]

end Tested

namespace Code

lemma test (b : Code k m F P) (β : ℝ) (N : Shape) : Tested β k (pullTest N F) := by
  induction b with
  | base _ f _ => exact mask_int β k N f
  | diff _ _ u v => exact u.sub v
  | scale c _ u => exact u.scale c

def mixedRead (N : Shape) (F G : Input → ℂ) (U : Field N) :=
  F (input U) * conj (G (input (reflectField U)))

lemma base_mixed (e : (N 2).val = 2*(r+1)) (b : block r 2 g) (f : Chart.Probe) :
    mixedRead N (fun U => f.f U) (fun U => g.f U) =
      fun U => ((orderedMask r f g).f (input U):ℂ) := by
  funext U
  simp only [mixedRead,Complex.conj_ofReal,orderedMask_at e b,Complex.ofReal_mul]

lemma test_base (β : ℝ) (f : Chart.Probe) (e : (N 2).val = 2*m)
    (b : Code k m G Q) :
    Tested β k (mixedRead N (fun U => f.f U) G) := by
  induction b with
  | base r g t => rw [base_mixed e t];exact mask_int β k N _
  | @diff m G H Q R a b u v =>
    have h := (u e).sub (v e)
    simpa only [Tested,mixedRead,map_sub,mul_sub] using h
  | scale c _ u =>
    have h := (u e).scale (conj c)
    simpa only [Tested,mixedRead,map_mul,mul_left_comm] using h

end Code

end YMCS.Marked.XJ.Match
end

/-! ## MixedInt -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Code
lemma tested (β : ℝ) (e : (N 2).val = 2*m) (a : Code k m F P) (b : Code k m G Q) :
    Tested β k (mixedRead N F G) := by
  induction a with
  | base r f t => exact test_base β f e b
  | diff _ _ u v =>
    have h := (u e b).sub (v e b)
    simpa only [Tested,mixedRead,sub_mul,mul_sub] using h
  | scale c _ u =>
    have h := (u e b).scale c
    simpa only [Tested,mixedRead,mul_assoc] using h
end Code

variable {R : Device}

lemma orient_mul (k : ℤ) (x y : ℂ) : oriented k (oriented k x * y) = x * oriented k y := by
  unfold oriented;split <;> simp

lemma orient_conj (k : ℤ) (x : ℂ) : conj (oriented k x) = oriented k (conj x) := by
  unfold oriented;split <;> rfl

def Family (β : ℝ) (k : ℤ) (u v : ℕ) := (j : ℕ) → Reader β k j u v

def choose (b : 0 ≤ β) (k : ℤ) (u v : ℕ) : Family β k u v :=
  fun j => Classical.choice (available b k j u v)

namespace Reader
variable {j : ℕ} (A : Reader β k j u v)

def matAt (P : Device) := P A.H A.V A.exactRead.1

def measureAt (t : ℕ) (M : Mat A.H.J) :=
  oriented k (trace M / (Chart.signedSum β k.natAbs j (dim t u v):ℂ))

lemma sub (t : ℕ) (M T : Mat A.H.J) :
    A.measureAt t (M-T) = A.measureAt t M - A.measureAt t T := by
  rw [measureAt,trace_sub,sub_div,orient_sub];rfl

lemma scale (t : ℕ) (z : ℂ) (M : Mat A.H.J) :
    A.measureAt t (oriented k z • M) = z * A.measureAt t M := by
  rw [measureAt,trace_smul,smul_eq_mul,mul_div_assoc,orient_mul];rfl

def scalarAt (m s : ℕ) (P : Device) := A.measureAt (m+s) (A.matAt P * A.H.T^s)
def mixedAt (m : ℕ) (P Q : Device) := A.measureAt (2*m) ((A.matAt Q)ᴴ * A.matAt P)

end Reader

end YMCS.Marked.XJ.Match
end

/-! ## TraceLimit -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Reader
variable {j : ℕ} (A : Reader β k j u v)

lemma scalar_sub (m s : ℕ) (P Q : Device) :
    A.scalarAt m s (minus P Q) = A.scalarAt m s P - A.scalarAt m s Q := by
  simp only [scalarAt,matAt,minus,Matrix.sub_mul,A.sub]

lemma scalar_scale (m s : ℕ) (c : ℂ) (P : Device) :
    A.scalarAt m s (multiply k c P) = c * A.scalarAt m s P := by
  simp only [scalarAt,matAt,multiply,Matrix.smul_mul,A.scale]

lemma scalar_read (y : 0 < s) (f₀ : block r 2 f) :
    A.scalarAt (r+1) s (register r f) =
      oriented k (approximant β k j (dim (r+1+s) u v) f) := by
  have g := (A.exactRead.2.2 r f f₀).1 (r+1+s) (by omega)
  rw [show r+1+s-(r+1) = s by omega] at g
  simp only [scalarAt,matAt,register,measureAt,g,approximant]

end Reader

theorem Code.trace_limit (a : Code k m F P) (b : 0 ≤ β) (y : 0 < s)
    (A : Family β k u v) :
    Tendsto (fun j => (A j).scalarAt m s P) atTop
      (𝓝 (expectation β k (pullTest (dim (m+s) u v) F))) := by
  induction a with
  | base r f h =>
    simp only [Reader.scalar_read _ y h]
    exact oriented_limit b k _ f
  | @diff r F G P Q p q x z =>
    simp only [Reader.scalar_sub]
    have w := x.sub z
    rw [← (p.test β (dim (r+s) u v)).subtract (q.test β _)] at w
    exact w
  | @scale r F P c p x =>
    simp only [Reader.scalar_scale]
    have w := x.const_mul c
    rw [← expect_factor] at w
    exact w

end YMCS.Marked.XJ.Match
end

/-! ## Polar -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Reader
variable {j : ℕ} (A : Reader β k j u v)

lemma mixed_sub (m : ℕ) (P Q R : Device) :
    A.mixedAt m (minus P Q) R = A.mixedAt m P R - A.mixedAt m Q R := by
  simp only [mixedAt,matAt,minus,Matrix.mul_sub,A.sub]

lemma mixed_scale (m : ℕ) (c : ℂ) (P Q : Device) :
    A.mixedAt m (multiply k c P) Q = c * A.mixedAt m P Q := by
  simp only [mixedAt,matAt,multiply,Matrix.mul_smul,A.scale]

lemma sub_mixed (m : ℕ) (P Q R : Device) :
    A.mixedAt m R (minus P Q) = A.mixedAt m R P - A.mixedAt m R Q := by
  simp only [mixedAt,matAt,minus,conjTranspose_sub,Matrix.sub_mul,A.sub]

lemma scale_mixed (m : ℕ) (c : ℂ) (P Q : Device) :
    A.mixedAt m Q (multiply k c P) = conj c * A.mixedAt m Q P := by
  simp only [mixedAt,matAt,multiply,conjTranspose_smul,starRingEnd_apply,Matrix.smul_mul]
  rw [show star (oriented k c) = oriented k (star c) from orient_conj k c,A.scale]

lemma mixed_read (f₀ : block r 2 f) (g₀ : block r 2 g) :
    A.mixedAt (r+1) (register r f) (register r g) =
      oriented k (approximant β k j (dim (2*(r+1)) u v) (orderedMask r f g)) := by
  simp only [mixedAt,matAt,register,measureAt,A.cross r f g f₀ g₀,approximant]

end Reader

end YMCS.Marked.XJ.Match
end

/-! ## CrossLimit -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


lemma double_height (h : 0 < m) (u v : ℕ) :
    (dim (2*m) u v 2).val = 2*m := Chart.height u v (by positivity)

namespace Code
lemma base_cross_limit (d : m = r+1) (c : block r 2 f) (a : Code k m G Q)
    (b : 0 ≤ β) (A : Family β k u v) :
    Tendsto (fun j => (A j).mixedAt m (register r f) Q) atTop
      (𝓝 (expectation β k (mixedRead (dim (2*m) u v) (fun U => f.f U) G))) := by
  induction a with
  | base l g z =>
    have w : l = r := by omega
    subst l
    simp only [Reader.mixed_read _ c z]
    rw [base_mixed (double_height (Nat.succ_pos r) u v) z]
    exact oriented_limit b k _ _
  | @diff m G H Q R p q x y =>
    simp only [Reader.sub_mixed]
    have t := (x d).sub (y d)
    have e := double_height p.pos u v
    rw [← (test_base β f e p).subtract (test_base β f e q)] at t
    unfold mixedRead
    simpa only [mixedRead,map_sub,mul_sub] using t
  | scale c _ x =>
    simp only [Reader.scale_mixed]
    have t := (x d).const_mul (conj c)
    rw [← expect_factor] at t
    unfold mixedRead
    simpa only [mixedRead,map_mul,mul_left_comm] using t

theorem cross_limit (h : Code k m F P) (a : Code k m G Q)
    (b : 0 ≤ β) (A : Family β k u v) :
    Tendsto (fun j => (A j).mixedAt m P Q) atTop
      (𝓝 (expectation β k (mixedRead (dim (2*m) u v) F G))) := by
  induction h with
  | base r f g => exact base_cross_limit rfl g a b A
  | @diff m F H P R p q x y =>
    simp only [Reader.mixed_sub]
    have t := (x a).sub (y a)
    have e := double_height p.pos u v
    rw [← (tested β e p a).subtract (tested β e q a)] at t
    unfold mixedRead
    simpa only [mixedRead,sub_mul] using t
  | scale c _ x =>
    simp only [Reader.mixed_scale]
    have t := (x a).const_mul c
    rw [← expect_factor] at t
    unfold mixedRead
    simpa only [mixedRead,mul_assoc] using t

end Code

end YMCS.Marked.XJ.Match
end

/-! ## Machine -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Reader
variable {j : ℕ} (A : Reader β k j u v)

lemma dim_nonempty (b : 0 ≤ β) : Nonempty A.H.J := by
  apply heat_nonempty
  have x := A.exactRead.2.1 1 one_pos
  rw [pow_one] at x
  rw [x,Complex.ofReal_re]
  exact signed_pos b _ _ _

lemma mixed_diag (m : ℕ) (P : Device) :
    (A.mixedAt m P P).re = sewn (A.matAt P) 1 /
      Chart.signedSum β k.natAbs j (dim (2*m) u v) := by
  rw [mixedAt,measureAt,orient_re,Complex.div_ofReal_re,sewn,pow_one]

lemma charge_bound (b : 0 ≤ β) (t m : ℕ) (P : Device) :
    ‖A.matAt P‖^2 ≤ (A.mixedAt m P P).re *
      Real.exp (resizeLog (Chart.signedSum β k.natAbs j) t (2*m) u v) *
      factor β k j t u v m := by
  haveI := A.dim_nonempty b
  refine (sewn_op (A.matAt P) 1).trans_eq ?_
  have s := signed_pos b k.natAbs j (dim (2*m) u v)
  rw [A.mixed_diag,resizeLog,Real.exp_sub,Real.exp_log s,Nat.cast_mul,Nat.cast_ofNat,factor]
  field_simp

lemma close (b : 0 ≤ β) (g : 0 < s) (P : Device)
    (z : ‖A.matAt P‖^2 ≤ D * factor β k j (r+1+s) u v (r+1)) :
    ‖A.scalarAt (r+1) s P‖^2 ≤
      D * Real.exp (2*resizeLog (Chart.signedSum β k.natAbs j) (r+1+s) s u v) := by
  have w := signed_pos b k.natAbs j (dim (r+1+s) u v)
  have y := signed_pos b k.natAbs j (dim s u v)
  have a := op_trace (Cut.frame A.H.positive) (A.matAt P) s
  rw [A.exactRead.2.1 s g,Complex.ofReal_re] at a
  rw [scalarAt,measureAt,orient_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg w.le,div_pow]
  have f := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow] at f
  exact (div_le_div_of_nonneg_right (f.trans (mul_le_mul_of_nonneg_right z (sq_nonneg _)))
    (sq_nonneg _)).trans_eq (remove_bulk w y rfl g D)

end Reader

end YMCS.Marked.XJ.Match
end

/-! ## Estimate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


def Estimate (β : ℝ) (k : ℤ) (t u v m : ℕ) (F : Input → ℂ) (D : ℝ) :=
  ∃ P : Device, Code k m F P ∧ ∀ A : Family β k u v, ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 D) ∧
    ∀ j, ‖(A j).matAt P‖^2 ≤ c j * factor β k j t u v m

lemma Code.estimate (h : Code k m F P) (b : 0 ≤ β) (t u v : ℕ) :
    Estimate β k t u v m F
      ((innerRP β k (pullTest (dim (2*m) u v) F) (pullTest (dim (2*m) u v) F)).re *
        Real.exp (penalty β k t (2*m) u v)) := by
  refine ⟨P,h,?_⟩
  intro A
  have g := Complex.continuous_re.continuousAt.tendsto.comp (h.cross_limit h b A)
  have z := g.mul (penalty_limit b k t (2*m) u v).rexp
  exact ⟨_,z,fun j => (A j).charge_bound b t m P⟩

namespace Estimate

lemma append (h : Estimate β k t u v m F D) (g : Estimate β k t u v n G E) :
    Estimate β k t u v (m+n) (thenRead m F G) (D*E) := by
  obtain ⟨P,x,g₁⟩ := h
  obtain ⟨Q,y,g₂⟩ := g
  refine ⟨_,x.append y,?_⟩
  intro A
  obtain ⟨f,a,b⟩ := g₁ A
  obtain ⟨w,c,e⟩ := g₂ A
  refine ⟨_,a.mul c,?_⟩
  intro j
  have r := b j
  have s := e j
  change ‖(A j).matAt Q * (A j).matAt P‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans ?_
  rw [mul_pow,mul_comm]
  refine (mul_le_mul r s (sq_nonneg _) ((sq_nonneg _).trans r)).trans_eq ?_
  rw [mul_mul_mul_comm,factor_mul]

end Estimate

end YMCS.Marked.XJ.Match
end

/-! ## Finish -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Estimate

lemma enlarge (h : Estimate β k t u v m F D) (p : D ≤ E) :
    Estimate β k t u v m F E := by
  obtain ⟨P,x,g⟩ := h
  refine ⟨P,x,?_⟩
  intro A
  obtain ⟨c,z,a⟩ := g A
  have w := z.add_const (E-D)
  rw [show D+(E-D) = E by ring] at w
  exact ⟨_,w,fun j => (a j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sub_nonneg.mpr p)) (Real.exp_pos _).le)⟩

lemma nonneg (h : Estimate β k t u v m F D) (b : 0 ≤ β) : 0 ≤ D := by
  obtain ⟨P,_,g⟩ := h
  obtain ⟨c,z,a⟩ := g (choose b k u v)
  refine ge_of_tendsto z (Eventually.of_forall fun j => ?_)
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (a j)) (Real.exp_pos _)

theorem finish (h : Estimate β k t u v m F D) (b : 0 ≤ β) (l : t = m+s) (g : 0 < s) :
    ‖expectation β k (pullTest (dim t u v) F)‖^2 ≤
      D * Real.exp (2*penalty β k t s u v) := by
  obtain ⟨P,x,f⟩ := h
  let A := choose b k u v
  obtain ⟨c,z,p⟩ := f A
  subst t
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 x.pos)
  | succ r =>
    exact le_of_tendsto_of_tendsto ((x.trace_limit b g A).norm.pow 2)
      (z.mul ((penalty_limit b k (r+1+s) s u v).const_mul 2).rexp)
      (Eventually.of_forall fun j => (A j).close b g P (p j))

theorem blank (b : 0 ≤ β) (g : 0 < t) (h : 0 < m) (k : ℤ) (u v : ℕ) :
    Estimate β k t u v m (fun _ => 1) 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have z : Code k (r+1) (fun _ => 1) (register r .empty) := by
    simpa only [Mask.empty,Complex.ofReal_one] using
      (Code.base (k:=k) r .empty (fun _ _ _ => rfl))
  refine ⟨_,z,?_⟩
  intro A
  refine ⟨_,tendsto_const_nhds,?_⟩
  intro j
  haveI := (A j).dim_nonempty b
  have q := (A j).exactRead
  have l := trace_power (Cut.frame (A j).H.positive) t
  rw [q.2.1 _ g,Complex.ofReal_re] at l
  rw [Reader.matAt,register,q.1.empty,one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le _ _) 2).trans
    (blank_factor (norm_nonneg _) (signed_pos b _ _ _) g l _)

end Estimate

end YMCS.Marked.XJ.Match
end

/-! ## Estimating -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace Estimate
variable {F : Input → ℂ}

lemma pad (b : 0 ≤ β) (g : 0 < t) (p : Estimate β k t u v m F D) (l : m ≤ n) :
    Estimate β k t u v n F D := by
  rcases l.eq_or_lt with rfl|j
  · exact p
  have e := p.append (blank b g (by omega : 0 < n-m) k u v)
  have x : thenRead m F (fun _ => 1) = F := by funext U; exact mul_one _
  rwa [Nat.add_sub_of_le l,x,mul_one] at e

end Estimate

variable {ι : Type}

/-- Arbitrary disjoint occupied intervals. Interior empty gaps have
operator cost one even when their lengths vary with the lattice. -/
theorem estimate_string (b : 0 ≤ β) (g : 0 < t) (S : Finset ι) (z w : ι → ℕ)
    (F : ι → Input → ℂ) (K : ι → ℝ) (p : ∀ j ∈ S, Estimate β k t u v (w j) (F j) (K j))
    (l : 0 < m) (d : Ordered S z w m) :
    Estimate β k t u v m (stringTest S z F) (∏ j ∈ S, K j) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|f
    · rw [show stringTest ∅ z F = fun _ => 1 by funext U; exact Finset.prod_empty,Finset.prod_empty]
      exact Estimate.blank b g l k u v
    obtain ⟨j,h,r⟩ := exists_max_image S z f
    have y : Ordered (S.erase j) z w (z j) := by
      constructor
      · intro i e
        obtain ⟨a,c⟩ := mem_erase.mp e
        exact ⟨(d.1 i c).1,d.2 i c j h a (r i c)⟩
      intro i c l f
      exact d.2 i (mem_of_mem_erase c) l (mem_of_mem_erase f)
    have a := ih (S.erase j) (erase_ssubset h) (fun i c => p i (mem_of_mem_erase c))
      (d.1 j h).1 y
    have v := ((a.append (p j h)).pad b g (d.1 j h).2)
    rw [prod_erase_mul _ _ h] at v
    have x : thenRead (z j) (stringTest (S.erase j) z F) (F j) = stringTest S z F := by
      funext U
      exact prod_erase_mul _ (fun i => F i (later (z i) U)) h
    rw [x] at v
    exact v

end YMCS.Marked.XJ.Match
end

/-! ## ComplexStrip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


lemma StripTest.code {M : ℝ} (h : StripTest r F M) (k : ℤ) :
    ∃ P, Code k (r+1) F P :=
  ⟨_,by simpa only [← funext h.recover] using (Code.from_block k h.encode).scale (M:ℂ)⟩

def Supported (r : ℕ) (F : Input → ℂ) :=
  ∀ U V : Input, (∀ (x : Index) (i : Axis), x 2 ≤ r → (i = 2 → x 2 < r) →
    U (x,i) = V (x,i)) → F U = F V

lemma code_complex (k : ℤ) (h : Supported r F) (f : Measurable F)
    (l : ∃ M, 0 < M ∧ ∀ U, ‖F U‖ ≤ M) :
    ∃ P, Code k (r+1) F P := by
  obtain ⟨M,p,g⟩ := l
  have x : StripTest r (fun U => ((F U).re:ℂ)) M :=
    ⟨p,fun _ => Complex.conj_ofReal _,fun U => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (g U),
      Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp f),
      fun U V e => by rw [h U V e]⟩
  have y : StripTest r (fun U => ((F U).im:ℂ)) M :=
    ⟨p,fun _ => Complex.conj_ofReal _,fun U => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (g U),
      Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp f),
      fun U V e => by rw [h U V e]⟩
  obtain ⟨P,a⟩ := x.code k
  obtain ⟨Q,b⟩ := y.code k
  have z := a.diff (b.scale (-Complex.I))
  have v : (fun U => ((F U).re:ℂ) - -Complex.I*((F U).im:ℂ)) = F := by
    funext U; rw [neg_mul,sub_neg_eq_add,mul_comm Complex.I,Complex.re_add_im]
  rw [v] at z
  exact ⟨_,z⟩

lemma Code.pay (h : Code k m F P) (b : 0 ≤ β) (t u v : ℕ) :
    Estimate β k t u v m F (stripSquare β k m u v F * Real.exp (penalty β k t (2*m) u v)) :=
  by
    have g (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
      rcases le_total x 0 with a|a
      · exact a.trans (sq_nonneg _)
      exact (Real.sq_sqrt a).symm.le
    exact (h.estimate b t u v).enlarge (mul_le_mul_of_nonneg_right (g _) (Real.exp_pos _).le)

end YMCS.Marked.XJ.Match
end

/-! ## ComplexBound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {z w : ι → ℕ} {F : ι → Input → ℂ}

/-- Exact signed product estimate. The auxiliary tori are even in
time. The measured torus is unrestricted. Each complex linear
combination stays intact inside its own reflected square. -/
theorem complex_string (b : 0 ≤ β) (k : ℤ) (u v : ℕ)
    (g : ∀ j ∈ S, Supported (w j) (F j) ∧ Measurable (F j) ∧
      ∃ M, 0 < M ∧ ∀ U, ‖F j U‖ ≤ M)
    (l : 0 < m) (q : 0 < s) (y : t = m+s) (h : Ordered S z (fun j => w j + 1) m) :
    ‖expectation β k (pullTest (dim t u v) (stringTest S z F))‖^2 ≤
      (∏ j ∈ S, (stripSquare β k (w j+1) u v (F j) *
        Real.exp (penalty β k t (2*(w j+1)) u v))) *
          Real.exp (2*penalty β k t s u v) := by
  have f (j : ι) (p : j ∈ S) :
      Estimate β k t u v (w j+1) (F j) (stripSquare β k (w j+1) u v (F j) *
        Real.exp (penalty β k t (2*(w j+1)) u v)) := by
    obtain ⟨a,i,d⟩ := g j p
    obtain ⟨P,T⟩ := code_complex k a i d
    exact T.pay b t u v
  exact (estimate_string b (by omega : 0 < t) S z _ F _ f l h).finish b y q

end YMCS.Marked.XJ.Match
end

/-! ## Leaf -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


/-- Any continuous complex function of the clover leaves, with the
same rule on all boxes. Constants and mesh-dependent coefficients are allowed. -/
structure LeafTest where
  value : ∀ {N : Shape}, Site N → Field N → ℂ
  cont : ∀ {N : Shape} (x : Site N), Continuous (value x)
  shift : ∀ {N : Shape} (x v : Site N) U, value x (slide v U) = value (x+v) U
  localize : ∀ {N M : Shape} (x : Site N) (y : Site M) U V,
    (∀ j z, blades U x j z = blades V y j z) → value x U = value y V

namespace LeafTest

def forceAt (β : ℝ) (i : Axis) : LeafTest where
  value x := H β x i
  cont _ := H_cont ..
  shift x v U := shifted_H v β x i U
  localize x y U V h := by
    have f : fan U x i = fan V y i := by
      funext z
      rcases z with ⟨_|_,t⟩ <;> simp only [fan_next,fan_prev,h]
    simp only [H,force,f,funext (h i)]

def cloverAt (β : ℝ) (p : Label) : LeafTest where
  value x U := Y β U x p
  cont _ := Y_continuous ..
  shift _ _ _ := Y_slide ..
  localize x y U V h := by
    have v (j : Axis) (s t : Bool) :
        leaf U x (j+1) (j+2) s t = leaf V y (j+1) (j+2) s t := h j (s,t)
    simp only [Y,clover,v]

def scale (A : LeafTest) (z : ℂ) : LeafTest where
  value x U := z * A.value x U
  cont _ := continuous_const.mul (A.cont _)
  shift x v U := by rw [A.shift]
  localize x y U V h := congrArg (z * ·) (A.localize x y U V h)

def sub (A B : LeafTest) : LeafTest where
  value x U := A.value x U - B.value x U
  cont _ := (A.cont _).sub (B.cont _)
  shift x v U := by rw [A.shift,B.shift]
  localize x y U V h := by rw [A.localize x y U V h,B.localize x y U V h]

variable (A : LeafTest)

def centered (β : ℝ) (k : ℤ) (x : Site N) := center β k (A.value x)

lemma supported (e : Cut N r) (h : LinkRP.margin r 2 x) : Early e (A.value x) :=
  ⟨A.cont _,fun U => A.localize _ _ _ _ (fun _ _ => leaf_same e U h _ _ _ _)⟩

lemma mean_uniform (β : ℝ) (k : ℤ) (x y : Site N) :
    expectation β k (A.value x) = expectation β k (A.value y) := by
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _ (A.cont x)]
  simp only [A.shift,add_sub_cancel]

lemma translate_center (β : ℝ) (k : ℤ) (x v : Site N) (U : Field N) :
    A.centered β k x (slide v U) = A.centered β k (x+v) U := by
  unfold centered center
  rw [A.shift,A.mean_uniform β k x (x+v)]

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## Axis -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


lemma space_shift (v : Site N) (z : v 2 = 0) (x : Site N) :
    reflectSite (x+v) = reflectSite x + v := by
  funext i
  by_cases h : i = 2
  · subst i
    rw [time_read,Pi.add_apply,Pi.add_apply,time_read,z];abel
  simp only [reflectSite,rev,Half.mirror,if_neg h,Pi.add_apply]
  abel

lemma space_field (v : Site N) (z : v 2 = 0) (U : Field N) :
    reflectField (slide v U) = slide v (reflectField U) := by
  funext ⟨x,i⟩
  by_cases h : i = 2
  · subst i
    rw [LinkRP.time]
    change (U (reflectSite x - Pi.single 2 1 + v, 2))⁻¹ = reflectField U (x+v,2)
    rw [LinkRP.time,space_shift v z]
    congr 3
    abel
  rw [LinkRP.space _ _ h]
  change U (reflectSite x + v, i) = reflectField U (x+v,i)
  rw [LinkRP.space _ _ h,space_shift v z]

namespace LeafTest
variable (A : LeafTest)

lemma norm_along (β : ℝ) (k : ℤ) (x y : Site N) (e : x 2 = y 2) :
    normRP β k (A.centered β k x) = normRP β k (A.centered β k y) := by
  have z : (y-x) 2 = 0 := by rw [Pi.sub_apply,e,sub_self]
  have f : Continuous (A.centered β k x) := (A.cont x).sub continuous_const
  unfold normRP innerRP
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _ (inner_cont f f)]
  simp only [space_field _ z,A.translate_center,add_sub_cancel]

def edge (N : Shape) (d : ℕ) := clockStep N ((d:ℤ)+3)

def size (β : ℝ) (k : ℤ) (N : Shape) (d : ℕ) :=
  normRP β k (A.centered β k (edge N d))

lemma edge_size (β : ℝ) (k : ℤ) {x : Chart.Index} (e : x 2 = d) :
    normRP β k (A.centered β k (pivot N + LocalPhase.node N x)) = A.size β k N d := by
  apply A.norm_along
  simp only [Pi.add_apply,pivot,LocalPhase.node,e,edge,clockStep,Pi.single_eq_same,
    Int.cast_add,Int.cast_natCast,Int.cast_ofNat,add_comm]

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## Origin -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


namespace LeafTest
variable (A : LeafTest) {M : Shape}

def mean (β : ℝ) (k : ℤ) (N : Shape) := expectation β k (A.value (pivot N))

def based (β : ℝ) (k : ℤ) (N : Shape) (x : Site M) (U : Field M) :=
  A.value x U - A.mean β k N

def port (β : ℝ) (k : ℤ) (N : Shape) (a : Index) (U : Input) :=
  A.based β k N (pivot N) (unpack (Unpaired.travel a U))

lemma port_local (w : Wide N) (β : ℝ) (k : ℤ) {a : Index} (h : a 2+7 ≤ r) :
    Supported r (A.port β k N a) := by
  intro U V g
  have z : Unpaired.inner (Unpaired.travel a U) = Unpaired.inner (Unpaired.travel a V) := by
    funext c
    have b := (c.1.2 2).isLt
    apply g (a + fun t => (c.1.2 t).val) c.2 <;> simp only [Pi.add_apply] <;> omega
  unfold port based
  congr 1
  apply A.localize
  intro i c
  rw [tile_blade w,tile_blade w,inner_unpack w,inner_unpack w,z]

lemma port_meas (β : ℝ) (k : ℤ) (N : Shape) (a : Index) :
    Measurable (A.port β k N a) := by
  have b : Continuous (A.based β k N (pivot N)) := (A.cont _).sub continuous_const
  exact b.measurable.comp (unpack_meas.comp
    (show Measurable (Unpaired.travel a) by unfold Unpaired.travel; fun_prop))

lemma port_bound (β : ℝ) (k : ℤ) (N : Shape) (a : Index) :
    ∃ B, 0 < B ∧ ∀ U, ‖A.port β k N a U‖ ≤ B := by
  have b : Continuous (A.based β k N (pivot N)) := (A.cont _).sub continuous_const
  obtain ⟨C,l⟩ := isCompact_univ.exists_bound_of_continuousOn b.continuousOn
  exact ⟨|C|+1,by positivity,fun U =>
    (l _ (Set.mem_univ _)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

lemma port_pull (β : ℝ) (k : ℤ) (N : Shape) (a : Index) :
    pullTest N (A.port β k N a) = A.centered β k (pivot N + LocalPhase.node N a) := by
  funext U
  rw [pullTest,port,based,travel_input,unpack_input,A.shift,centered,center,
    mean,A.mean_uniform β k (pivot N) (pivot N + LocalPhase.node N a)]

lemma port_field (w : Wide N) (v : Wide M) (β : ℝ) (k : ℤ) (s : ℕ) (a : Index) (U : Field M) :
    A.port β k N a (Unpaired.later s (input U)) = A.based β k N (addressed M s a) U := by
  rw [port,based,later_travel,travel_input,based,addressed,← A.shift,
    A.localize (pivot N) (pivot M) _ _ (same_blades w v _)]

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## Across -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {M : Shape}

def basedWord (β : ℝ) (k : ℤ) (N : Shape) (S : Finset ι)
    (x : ι → Site M) (J : ι → LeafTest) :=
  moment β k (fun i => (J i).based β k N (x i)) S

def centeredProduct (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site M) (J : ι → LeafTest) :=
  moment β k (fun i => (J i).centered β k (x i)) S

lemma based_move (β : ℝ) (k : ℤ) (N : Shape) (S : Finset ι)
    (x : ι → Site M) (J : ι → LeafTest) (v : Site M) :
    basedWord β k N S x J = basedWord β k N S (fun i => x i + v) J := by
  have c : Continuous (fun U => ∏ i ∈ S, (J i).based β k N (x i) U) :=
    continuous_finsetProd _ (fun i _ => ((J i).cont _).sub continuous_const)
  unfold basedWord moment
  rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ c]
  simp only [LeafTest.based,LeafTest.shift]

theorem transported (b : 0 ≤ β) (big : Wide N) (shape : dim t u v = N)
    (w : Wide (paired d u v)) (k : ℤ) (l : 0 < m) (q : 0 < s) (y : t = m+s)
    (S : Finset ι) (z : ι → ℕ) (a : ι → Index) (J : ι → LeafTest)
    (h : Ordered S z (fun _ => width d) m) (p : ∀ j ∈ S, a j 2 = d) :
    ‖basedWord β k (paired d u v) S (fun i => addressed N (z i) (a i)) J‖^2 ≤
      (∏ i ∈ S, ((J i).size β k (paired d u v) d ^ 2 *
        Real.exp (penalty β k t (2*width d) u v))) * Real.exp (2*penalty β k t s u v) := by
  subst N
  let F := fun j => (J j).port β k (paired d u v) (a j)
  have g (j : ι) (e : j ∈ S) : Supported (2*d+8) (F j) ∧ Measurable (F j) ∧
      ∃ B, 0 < B ∧ ∀ U, ‖F j U‖ ≤ B :=
    ⟨(J j).port_local w β k (by rw [p j e];omega),(J j).port_meas ..,(J j).port_bound ..⟩
  have a₁ := complex_string (w:=fun _ => 2*d+8) b k u v g l q y h
  have e : pullTest (dim t u v) (stringTest S z F) =
      fun U => ∏ i ∈ S, (J i).based β k (paired d u v) (addressed (dim t u v) (z i) (a i)) U := by
    funext U
    exact prod_congr rfl fun j _ => (J j).port_field w big β k (z j) (a j) U
  rw [e] at a₁
  refine a₁.trans_eq (congrArg (· * _) (prod_congr rfl ?_))
  intro j f
  change normRP β k (pullTest (paired d u v) (F j))^2 * _ = _
  unfold F
  rw [LeafTest.port_pull,LeafTest.edge_size _ _ _ (p j f)]
  rfl

end YMCS.Marked.XJ.Match
end

/-! ## ClearBound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {x : ι → Site N}

theorem based_clear (b : 0 ≤ β) (big : Wide N) (shape : dim t u v = N) (sizeT : t = (N 2).val)
    (w : Wide (paired d u v)) (k : ℤ) (g : 0 < d)
    (a : TimeClear d S x) (o : S.Nonempty) (J : ι → LeafTest) :
    ‖basedWord β k (paired d u v) S x J‖^2 ≤
      (∏ i ∈ S, ((J i).size β k (paired d u v) d ^ 2 *
        Real.exp (penalty β k t (2*width d) u v))) *
          Real.exp (2*penalty β k t (2*d) u v) := by
  obtain ⟨V,y⟩ := a.spaced o
  let X i := x i+V
  have h := a.1
  have z := transported b big shape w k (by omega : 0 < (N 2).val-2*d)
    (by omega : 0 < 2*d) (by omega) S (fun i => startAt d (X i)) (fun i => offsets d (X i)) J
    y.order (fun _ _ => if_pos rfl)
  rw [based_move β k _ S x J V]
  refine le_trans (le_of_eq ?_) z
  unfold basedWord moment
  congr 2
  apply congrArg (expectation β k)
  funext U
  refine prod_congr rfl fun j f => ?_
  dsimp only
  rw [start_read d (X j) (Nat.le_of_succ_le (y.1 j f).1)]

lemma per_factor {D P Q : ℝ} {A : ι → ℝ} (z : ∀ i, 0 ≤ A i)
    (h : 0 ≤ P) (q : 1 ≤ Q) (o : S.Nonempty)
    (w : D^2 ≤ (∏ i ∈ S, (A i^2 * P)) * Q) :
    D ≤ ∏ i ∈ S, (Real.sqrt (P*Q) * A i) := by
  have v : 0 ≤ Q := by linarith
  apply le_of_sq_le_sq _ (prod_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (z i)))
  refine w.trans ?_
  have t := le_self_pow₀ q (card_pos.mpr o).ne'
  refine (mul_le_mul_of_nonneg_left t
    (prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) h)).trans_eq ?_
  rw [← Finset.prod_const,← Finset.prod_mul_distrib,← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_pow,Real.sq_sqrt (mul_nonneg h v)]
  ring

end YMCS.Marked.XJ.Match
end

/-! ## Recenter -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ι : Type} {S : Finset ι} {C : ι → ℝ}

lemma heterogeneous {F : ι → Field N → ℂ} (f : ∀ i, Continuous (F i)) (y : ∀ i, 0 ≤ C i)
    (t : ∀ T ⊆ S, ‖moment β k F T‖ ≤ ∏ i ∈ T, C i) :
    ‖moment β k (fun i => center β k (F i)) S‖ ≤ ∏ i ∈ S, 2*C i := by
  rw [expand_moment β k S f]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=∑ _ ∈ S.powerset, ∏ i ∈ S, C i) (sum_le_sum ?_) ?_)
  · intro T u
    have h := mem_powerset.mp u
    have a : ‖shifts β k F (S \ T)‖ ≤ ∏ i ∈ S \ T, C i := by
      rw [shifts,norm_prod]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro i v
      have p := t {i} (singleton_subset_iff.mpr (mem_sdiff.mp v).1)
      rw [norm_neg]
      simpa only [moment,prod_singleton] using p
    rw [norm_mul]
    exact (mul_le_mul a (t T h) (norm_nonneg _)
      (prod_nonneg fun i _ => y i)).trans_eq (prod_sdiff h)
  simp [Finset.prod_mul_distrib]

lemma base_invariance (A : LeafTest) (b : 0 ≤ β) (k : ℤ) (M : Shape) (x : Site N) :
    center β k (A.based β k M x) = A.centered β k x := by
  funext U
  unfold LeafTest.based LeafTest.centered center
  rw [← lin_sub β k (A.cont x) continuous_const,normalized b]
  exact sub_sub_sub_cancel_right _ _ _

theorem eliminate_means (b : 0 ≤ β) (k : ℤ) (M : Shape) (x : ι → Site N)
    (J : ι → LeafTest) (y : ∀ i, 0 ≤ C i)
    (h : ∀ T ⊆ S, ‖basedWord β k M T x J‖ ≤ ∏ i ∈ T, C i) :
    ‖centeredProduct β k S x J‖ ≤ ∏ i ∈ S, 2*C i := by
  have f (i : ι) : Continuous ((J i).based β k M (x i)) :=
    ((J i).cont _).sub continuous_const
  have z := heterogeneous (β:=β) (k:=k) f y h
  simp only [base_invariance _ b] at z
  exact z

end YMCS.Marked.XJ.Match
end

/-! ## Reduction -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {ι : Type} {S : Finset ι} {x : ι → Site N} {P Q : ℝ}

theorem product_estimate (b : 0 ≤ β) (big : Wide N) (shape : dim t u v = N)
    (sizeT : t = (N 2).val) (w : Wide (paired d u v)) (k : ℤ) (g : 0 < d)
    (a : TimeClear d S x) (J : ι → LeafTest)
    (p : Real.exp (penalty β k t (2*width d) u v) ≤ P)
    (q : Real.exp (2*penalty β k t (2*d) u v) ≤ Q) (e : 1 ≤ Q) :
    ‖centeredProduct β k S x J‖ ≤
      ∏ i ∈ S, (2 * Real.sqrt (P*Q) * (J i).size β k (paired d u v) d) := by
  let C := fun i => Real.sqrt (P*Q) * (J i).size β k (paired d u v) d
  have y (i : ι) : 0 ≤ C i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [mul_assoc]
  apply eliminate_means b k (paired d u v) x J y
  intro T f
  rcases T.eq_empty_or_nonempty with rfl|o
  · simp only [basedWord,moment,prod_empty,normalized b,norm_one,le_rfl]
  have z := based_clear b big shape sizeT w k g (a.subset f) o J
  have y₀ := (Real.exp_pos _).le.trans p
  refine per_factor (A:=fun i => (J i).size β k (paired d u v) d)
    (fun _ => Real.sqrt_nonneg _) y₀ e o (z.trans ?_)
  exact mul_le_mul (prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    fun _ _ => mul_le_mul_of_nonneg_left p (sq_nonneg _)) q
    (Real.exp_pos _).le (prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) y₀)

variable {ρ : ℝ}

def UniformTest (k : ℤ) (ρ C : ℝ) (w : Mesh 1) :=
  ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), TimeClear (blocks ρ w) S x →
  ∀ J : ι → LeafTest,
    ‖centeredProduct (beta 1 w.a) k S x J‖ ≤
      ∏ i ∈ S, C * (J i).size (beta 1 w.a) k (shortShape ρ w) (blocks ρ w)

/-- Simultaneous bound for every order and every choice of complex
local kernels, centered on the measured box. Each factor on the right
uses its own mean on a shorter box and a single fixed time. -/
theorem reduce_all (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L, UniformTest k ρ C w := by
  obtain ⟨P,Q,a,b,c⟩ := pressure_bounds k h p
  let A := doubleArm L p
  let U := physicalArm h 0
  let V := physicalArm h 1
  have z := (rect_limit A U V (spacing L)).eventually (wide_eventually (rect_pos A U V))
  refine ⟨2*Real.sqrt (P*(Q+1)),by positivity,?_⟩
  filter_upwards [wide_eventually h,z,c] with w d e f ι S x v J
  exact product_estimate (beta_pos w).le d (identity_dim w.sides) rfl e k (blocks_pos ρ w)
    v J f.1 (f.2.trans (le_add_of_nonneg_right zero_le_one)) (le_add_of_nonneg_left b)

end YMCS.Marked.XJ.Match
end

/-! ## Windows -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}

open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


/-- Uniform weights at offsets -j,...,j (each offset stands for two links). -/
def flat (j : ℕ) : Window (Fin (2*j+1)) where
  offset i := (i.val:ℤ) - j
  mass _ := ((2*(j:ℝ)+1))⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  flip := Fin.revPerm
  rev i := by simp only [Fin.revPerm_apply,Fin.val_rev];omega
  even _ := rfl

lemma flat_fits (d : ℕ) : (flat (d/2)).fits d := by
  intro i
  dsimp [flat]
  omega

namespace LeafTest
variable (A : LeafTest)

def path (β : ℝ) (k : ℤ) (x : Site N) : Path N where
  atTime t := A.centered β k (x+clockStep N t)
  cont _ := (A.cont _).sub continuous_const
  cov t s U := by rw [A.translate_center,clock_add,add_assoc]

lemma edge_room (e : (N 2).val = 2*width d) : LinkRP.margin (2*d+8) (d+2) (edge N d) := by
  have g : (edge N d 2).val = d+3 := by
    rw [edge,clockStep,Pi.single_eq_same,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ZMod.val_natCast_of_lt (by unfold width at e;omega : d+3 < (N 2).val)
  unfold LinkRP.margin
  omega

def average (β : ℝ) (k : ℤ) (N : Shape) (d : ℕ) :=
  (flat (d/2)).smear (A.path β k (edge N d)) 0

def testNorm (β : ℝ) (k : ℤ) (N : Shape) (d : ℕ) :=
  normRP β k (A.average β k N d)

lemma flat_bound (b : 0 ≤ β) (k : ℤ) (h : (N 2).val = 2*width d) :
    A.size β k N d ≤ A.testNorm β k N d := by
  have e : Cut N (2*d+8) := by unfold Cut;rw [h]; unfold width;omega
  have z : (A.path β k (edge N d)).Safe e 0 d :=
    fun _ j l => early_center β k (A.supported e (room_of_margin e (edge_room h) _ j l))
  have x := (flat (d/2)).dominate b k z (flat_fits d)
  simp only [path,clock_zero,add_zero] at x
  exact x

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## WindowCriterion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ρ C : ℝ} {w : Mesh 1} {ι : Type} {S : Finset ι} {x : ι → Site w.sides}

def readingAt (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) :=
  A.testNorm (beta 1 w.a) k (shortShape ρ w) (blocks ρ w)

lemma reading_nn (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) : 0 ≤ readingAt k ρ w A :=
  Real.sqrt_nonneg _

lemma UniformTest.windowed (t : UniformTest k ρ C w) (b : 0 ≤ C)
    (a : TimeClear (blocks ρ w) S x) (J : ι → LeafTest) :
    ‖centeredProduct (beta 1 w.a) k S x J‖ ≤ ∏ j ∈ S, C * readingAt k ρ w (J j) :=
  (t ι S x a J).trans (prod_le_prod (fun _ _ => mul_nonneg b (Real.sqrt_nonneg _))
    (fun i _ => mul_le_mul_of_nonneg_left
      ((J i).flat_bound (beta_pos w).le k (paired_time _ _ _)) b))

theorem window_criterion (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
    ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), TimeClear (blocks ρ w) S x →
    ∀ J : ι → LeafTest,
      ‖centeredProduct (beta 1 w.a) k S x J‖ ≤ ∏ j ∈ S, C * readingAt k ρ w (J j) := by
  obtain ⟨C,b,f⟩ := reduce_all k h p
  refine ⟨C,b,?_⟩
  filter_upwards [f] with w t ι S x a J
  exact t.windowed b a J

end YMCS.Marked.XJ.Match
end

/-! ## Ward -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


namespace LeafTest

def response (β : ℝ) (i : Axis) (s : Side) (x : Site N) (U : Field N) : ℂ :=
  ↑(β * contract x i (perpendicular i s) U - 3*flux x i s U)

lemma response_dep {M : Shape} (β : ℝ) (i : Axis) (s : Side) (x : Site N) (y : Site M)
    (U : Field N) (V : Field M) (h : ∀ j z, blades U x j z = blades V y j z) :
    response β i s x U = response β i s y V := by
  have f : fan U x i = fan V y i := by
    funext z
    rcases z with ⟨_|_,t⟩ <;> simp only [fan_next,fan_prev,h]
  have v (j : Axis) (l t : Bool) :
      leaf U x (j+1) (j+2) l t = leaf V y (j+1) (j+2) l t := h j (l,t)
  cases s <;> simp only [response,contract,A,clover,v,f,flux,stripe]

/-- Force contraction, including the mixed-index contact term. -/
def ward (β : ℝ) (i : Axis) (s : Side) : LeafTest where
  value := response β i s
  cont x := Complex.continuous_ofReal.comp ((continuous_const.mul
    (contract_cont x i (perpendicular i s))).sub (continuous_const.mul (flux_cont x i s)))
  shift x v U := by
    refine response_dep _ _ _ _ _ _ _ ?_
    intro j z
    simp only [blades,leaf,path_slide,face_slide,addr_back]
    rfl
  localize x y U V := response_dep _ _ _ x y U V

theorem ward_derivative (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F)
    (o : Away x i F) (s : Side) :
    HasDerivAt (coupledSource β k x i s 1 1 F)
      (expectation β k (fun U => F U * (ward β i s).value x U)) 0 :=
  all_axes w β k f o s

lemma ward_diag (β : ℝ) (i : Axis) (x : Site N) :
    (ward β i none).value x = (forceAt β i).value x := by
  funext U
  simp only [ward,response,perpendicular,contract,sum_vector,flux,stripe,forceAt,H,mul_zero,
    sub_zero,Complex.ofReal_mul]

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## Detectors -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


namespace LeafTest

lemma center_scale (A : LeafTest) (β : ℝ) (k : ℤ) (x : Site N) (z : ℂ) :
    (A.scale z).centered β k x = fun U => z * A.centered β k x U := by
  funext U
  simp only [centered,center,scale,expect_factor,mul_sub]

lemma center_sub (A B : LeafTest) (β : ℝ) (k : ℤ) (x : Site N) :
    (A.sub B).centered β k x = fun U => A.centered β k x U - B.centered β k x U := by
  funext U
  unfold centered center sub
  simp only [← lin_sub β k (A.cont x) (B.cont x)]
  ring

lemma center_cont (A : LeafTest) (β : ℝ) (k : ℤ) (x : Site N) :
    Continuous (A.centered β k x) := (A.cont _).sub continuous_const

def curvature (a β : ℝ) (p : Label) :=
  (cloverAt β p).scale (((a:ℂ)^3)⁻¹)

def insertion (a β : ℝ) (k : ℤ) (i : Axis) (s : Side) :=
  (ward β i s).scale (unitCurrent a β k)

theorem curvature_eq (a β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    (curvature a β p).centered β k x = localQ a β k p x := by
  rw [curvature,center_scale]
  funext U
  simp only [localQ,target,centered,center,cloverAt,div_eq_inv_mul]

theorem insertion_diag (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :
    (insertion a β k i none).centered β k x = current a β k x i := by
  rw [insertion,center_scale,centered,ward_diag]
  rfl

structure Detector where
  label : Label
  dir : Axis
  side : Side
  aligned : label.val = (dir,perpendicular dir side) ∨ label.val = (perpendicular dir side,dir)

def forward (p : Label) : Detector :=
  ⟨p, p.val.1,(has_side p.val.1 p.val.2).choose, .inl (by rw [(has_side p.val.1 p.val.2).choose_spec])⟩

def backward (p : Label) : Detector :=
  ⟨p, p.val.2,(has_side p.val.2 p.val.1).choose, .inr (by rw [(has_side p.val.2 p.val.1).choose_spec])⟩

def diagonal (i : Axis) : Detector := ⟨Cyclic.diag i,i,none,Or.inl rfl⟩

def discrepancy (a β : ℝ) (k : ℤ) (p : Detector) :=
  (curvature a β p.label).sub (insertion a β k p.dir p.side)

theorem discrepancy_diag (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :
    (discrepancy a β k (diagonal i)).centered β k x = residual a β k x i := by
  rw [discrepancy,center_sub,curvature_eq]
  simp only [diagonal,insertion_diag]
  rfl

end LeafTest

end YMCS.Marked.XJ.Match
end

/-! ## Split -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


namespace LeafTest

lemma edge_safe (A : LeafTest) (β : ℝ) (k : ℤ)
    (t : (N 2).val = 2*width d) (e : Cut N (2*d+8)) :
    Early e (A.centered β k (edge N d)) := by
  apply early_center
  apply A.supported
  have h := edge_room t
  unfold LinkRP.margin at *
  omega

lemma size_split (A B : LeafTest) (b : 0 ≤ β) (k : ℤ) (t : (N 2).val = 2*width d) :
    A.size β k N d ≤ B.size β k N d + (A.sub B).size β k N d := by
  have e : Cut N (2*d+8) := by unfold Cut;rw [t]; unfold width;omega
  unfold size
  rw [center_sub]
  exact norm_sum b k (A.edge_safe _ _ t e) (B.edge_safe _ _ t e)

end LeafTest

variable {ι : Type} {S : Finset ι} {x : ι → Site N} {j : ι}

lemma replace_prod {f g p : ι → ℂ} (h : j ∈ S)
    (a : p j = f j - g j)
    (u : ∀ i ∈ S, i ≠ j → f i = g i ∧ p i = g i) :
    (∏ i ∈ S, f i) - (∏ i ∈ S, g i) = ∏ i ∈ S, p i := by
  have c : ∏ i ∈ S.erase j, f i = ∏ i ∈ S.erase j, g i := by
    apply prod_congr rfl
    exact fun i e => (u i (mem_erase.mp e).2 (mem_erase.mp e).1).1
  have d : ∏ i ∈ S.erase j, p i = ∏ i ∈ S.erase j, g i := by
    apply prod_congr rfl
    exact fun i e => (u i (mem_erase.mp e).2 (mem_erase.mp e).1).2
  rw [← mul_prod_erase S f h,← mul_prod_erase S g h,← mul_prod_erase S p h,a,c,d,sub_mul]

lemma change_one (β : ℝ) (k : ℤ) (h : j ∈ S) (A B : ι → LeafTest)
    (t : ∀ i ∈ S, i ≠ j → A i = B i) (x : ι → Site N) :
    centeredProduct β k S x A - centeredProduct β k S x B =
    centeredProduct β k S x (Function.update B j ((A j).sub (B j))) := by
  unfold centeredProduct moment
  rw [lin_sub β k (continuous_finsetProd S fun i _ => (A i).center_cont β k (x i))
    (continuous_finsetProd S fun i _ => (B i).center_cont β k (x i))]
  apply congrArg (expectation β k)
  funext U
  apply replace_prod h
  · simp only [Function.update_self,LeafTest.center_sub]
  intro i e f
  simp only [Function.update_of_ne f,t i e f,and_self]

end YMCS.Marked.XJ.Match
end

/-! ## Telescopic -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ι α : Type} {S : Finset ι}

/-- A discrete telescoping lemma, allowing the estimates to refer to a
coordinate chosen between the two original assignments. -/
lemma telescope (M : (ι → α) → ℂ) (A B : ι → α)
    (c : ∀ f, (∀ i ∈ S, f i = A i) → M f = M A)
    (step : ∀ j ∈ S, ∀ f g : ι → α, f j = A j → g j = B j →
      (∀ i ∈ S, i ≠ j → f i = g i) → (∀ i ∈ S, g i = A i ∨ g i = B i) →
        ‖M f - M g‖ ≤ E) :
    ‖M A - M B‖ ≤ S.card * E := by
  let H (T : Finset ι) (i : ι) := if i ∈ T then A i else B i
  have h (T : Finset ι) (t : T ⊆ S) : ‖M (H T) - M B‖ ≤ T.card * E := by
    induction T using Finset.induction_on with
    | empty =>
      have z : H ∅ = B := by ext i; simp [H]
      simp [z]
    | @insert j T e ih =>
      have a := insert_subset_iff.mp t
      have b : ‖M (H (insert j T)) - M (H T)‖ ≤ E := by
        refine step j a.1 _ _ (by simp [H]) (by simp [H,e]) ?_ ?_
        · intro i _ u
          simp [H,u]
        intro i _
        by_cases l : i ∈ T <;> simp [H,l]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (M (H T)) _).trans ((add_le_add b (ih a.2)).trans_eq ?_)
      rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  rw [← c (H S) (fun i u => by simp [H,u])]
  exact h S Subset.rfl


end YMCS.Marked.XJ.Match
end

/-! ## AllSteps -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ι : Type} {S : Finset ι} {C ρ : ℝ} {w : Mesh 1} {x : ι → Site w.sides}

def sharpAt (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) :=
  A.size (beta 1 w.a) k (shortShape ρ w) (blocks ρ w)

lemma sharp_nn (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) : 0 ≤ sharpAt k ρ w A :=
  Real.sqrt_nonneg _

lemma sharp_window (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) :
    sharpAt k ρ w A ≤ readingAt k ρ w A := A.flat_bound (beta_pos w).le k (paired_time ..)

theorem UniformTest.telescope_bound (t : UniformTest k ρ C w) (c : 0 ≤ C)
    (a : TimeClear (blocks ρ w) S x) (A B : ι → LeafTest)
    (b : ∀ i ∈ S, sharpAt k ρ w (B i) ≤ D)
    (e : ∀ i ∈ S, sharpAt k ρ w ((A i).sub (B i)) ≤ E) :
    ‖centeredProduct (beta 1 w.a) k S x A - centeredProduct (beta 1 w.a) k S x B‖ ≤
      S.card * (C * E * (C * (D + E))^(S.card-1)) := by
  refine telescope (centeredProduct _ _ _ _) A B ?_ ?_
  · intro f h
    apply congrArg (expectation _ _)
    funext U
    exact prod_congr rfl fun i u => by simp only [h i u]
  intro j v f g s l h m
  let P := Function.update g j ((f j).sub (g j))
  rw [change_one _ _ v f g h]
  refine (t _ _ x a P).trans ?_
  change (∏ i ∈ S, C * sharpAt k ρ w (P i)) ≤ _
  rw [← mul_prod_erase S _ v,← card_erase_of_mem v,← prod_const]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun i _ => mul_nonneg c (sharp_nn ..))
    (mul_nonneg c ((sharp_nn ..).trans (e j v)))
  · simp only [P,Function.update_self,s,l]
    exact mul_le_mul_of_nonneg_left (e _ v) c
  apply prod_le_prod (fun i _ => mul_nonneg c (sharp_nn ..))
  intro i u
  obtain ⟨n,o⟩ := mem_erase.mp u
  simp only [P,Function.update_of_ne n]
  apply mul_le_mul_of_nonneg_left _ c
  rcases m i o with p|p <;> rw [p]
  · exact ((A i).size_split (B i) (beta_pos w).le k (paired_time ..)).trans (add_le_add (b i o) (e i o))
  exact (b i o).trans (le_add_of_nonneg_right ((sharp_nn ..).trans (e i o)))


end YMCS.Marked.XJ.Match
end

/-! ## LimitRule -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ρ : ℝ} {ι : Type} {S : Finset ι}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ε : α → ℝ}

def trial (k : ℤ) (w : Mesh 1) (S : Finset ι) (x : ι → Site w.sides) (J : ι → LeafTest) :=
  centeredProduct (beta 1 w.a) k S x J

/-- Any fixed order and any approaching sequence or net of meshes.
All the tests controlling this conclusion use a single auxiliary torus per mesh. -/
theorem all_orders (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (v : Tendsto w H (approach thermalNode L))
    (x : ∀ u, ι → Site (w u).sides) (A B : α → ι → LeafTest)
    (a : ∀ᶠ u in H, TimeClear (blocks ρ (w u)) S (x u))
    (b : ∀ᶠ u in H, ∀ i ∈ S, sharpAt k ρ (w u) (B u i) ≤ D)
    (e : ∀ᶠ u in H, ∀ i ∈ S, sharpAt k ρ (w u) ((A u i).sub (B u i)) ≤ ε u)
    (l : Tendsto ε H (𝓝 0)) :
    Tendsto (fun u => trial k (w u) S (x u) (A u) - trial k (w u) S (x u) (B u)) H (𝓝 0) := by
  obtain ⟨C,c,m⟩ := reduce_all k h p
  have g : Tendsto (fun u => S.card * (C * ε u * (C * (D + ε u))^(S.card-1))) H (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((l.const_mul C).mul (((l.const_add D).const_mul C).pow (S.card-1))).const_mul (S.card:ℝ))
  apply squeeze_zero_norm' _ g
  filter_upwards [v.eventually m,a,b,e] with u t d f j
  exact t.telescope_bound c d (A u) (B u) f j

theorem window_orders (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (v : Tendsto w H (approach thermalNode L))
    (x : ∀ u, ι → Site (w u).sides) (A B : α → ι → LeafTest)
    (a : ∀ᶠ u in H, TimeClear (blocks ρ (w u)) S (x u))
    (b : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) (B u i) ≤ D)
    (e : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) ((A u i).sub (B u i)) ≤ ε u)
    (l : Tendsto ε H (𝓝 0)) :
    Tendsto (fun u => trial k (w u) S (x u) (A u) - trial k (w u) S (x u) (B u)) H (𝓝 0) :=
  all_orders k h p v x A B a
    (b.mono fun _ f i y => (sharp_window ..).trans (f i y))
    (e.mono fun _ f i y => (sharp_window ..).trans (f i y)) l


end YMCS.Marked.XJ.Match
end

/-! ## CurrentCriterion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open LeafTest
variable {ρ : ℝ} {ι : Type} {S : Finset ι}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ε : α → ℝ}

def Qtest (w : Mesh 1) (p : Detector) :=
  curvature w.a (beta 1 w.a) p.label

def Jtest (k : ℤ) (w : Mesh 1) (p : Detector) :=
  LeafTest.insertion w.a (beta 1 w.a) k p.dir p.side

def Rtest (k : ℤ) (w : Mesh 1) (p : Detector) :=
  LeafTest.discrepancy w.a (beta 1 w.a) k p

def cloverMoment (k : ℤ) (w : Mesh 1) (S : Finset ι) (x : ι → Site w.sides) (P : ι → Detector) :=
  moment (beta 1 w.a) k (fun i => localQ w.a (beta 1 w.a) k (P i).label (x i)) S

def currentMoment (k : ℤ) (w : Mesh 1) (S : Finset ι) (x : ι → Site w.sides) (P : ι → Detector) :=
  trial k w S x (fun i => Jtest k w (P i))

/-- Conditional matching in physical units for either orientation of
each mixed current, with its contact correction and with exact signed centering. -/
theorem current_match (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ)
    (v : Tendsto w H (approach thermalNode L))
    (x : ∀ u, ι → Site (w u).sides) (P : α → ι → Detector)
    (a : ∀ᶠ u in H, TimeClear (blocks ρ (w u)) S (x u))
    (b : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) (Jtest k (w u) (P u i)) ≤ D)
    (e : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) (Rtest k (w u) (P u i)) ≤ ε u)
    (l : Tendsto ε H (𝓝 0)) :
    Tendsto (fun u => cloverMoment k (w u) S (x u) (P u) -
      currentMoment k (w u) S (x u) (P u)) H (𝓝 0) := by
  have z := window_orders k h p v x (fun u i => Qtest (w u) (P u i))
    (fun u i => Jtest k (w u) (P u i)) a b e l
  simpa only [cloverMoment,currentMoment,trial,centeredProduct,Qtest,curvature_eq] using z

theorem match_transfer (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ)
    (v : Tendsto w H (approach thermalNode L))
    (x : ∀ u, ι → Site (w u).sides) (P : α → ι → Detector)
    (a : ∀ᶠ u in H, TimeClear (blocks ρ (w u)) S (x u))
    (b : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) (Jtest k (w u) (P u i)) ≤ D)
    (e : ∀ᶠ u in H, ∀ i ∈ S, readingAt k ρ (w u) (Rtest k (w u) (P u i)) ≤ ε u)
    (l : Tendsto ε H (𝓝 0)) {z : ℂ}
    (t : Tendsto (fun u => currentMoment k (w u) S (x u) (P u)) H (𝓝 z)) :
    Tendsto (fun u => cloverMoment k (w u) S (x u) (P u)) H (𝓝 z) := by
  simpa only [sub_add_cancel,zero_add] using (current_match k h p v x P a b e l).add t


end YMCS.Marked.XJ.Match
end

/-! ## Pillars -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


/-- A line of n pairs, before the bound on individual readings.
Eight-link tiles are copied twice as often in the two spatial directions. -/
abbrev XY (n : ℕ) := Fin (2*n) × Fin (2*n)
abbrev cube (n : ℕ) := board 7 (2*n)

def tileLine (n : ℕ) (p : XY n × Fin n) : Slots (2*n) :=
  ![p.1.1,p.1.2,⟨p.2.val,Nat.lt_of_lt_of_le p.2.isLt (by omega)⟩]

lemma tile_inj (n : ℕ) : Function.Injective (tileLine n) := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1))
    (by have g := congrArg Fin.val (congrFun h 2); exact Fin.ext g)

def jump (j l : ℕ) : Chart.Index := Pi.single 2 (16*j+l)

lemma jump_site (N : Shape) (j l : ℕ) :
    LocalPhase.node N (jump j l) = displacement 7 N 2 j + clockStep N l := by
  funext i
  by_cases h : i = 2
  · subst i
    simp only [LocalPhase.node,jump,Pi.add_apply,displacement,clockStep,Pi.single_eq_same,
      Int.cast_natCast,Chart.span,show 16*j=2*j*(7+1) by ring,Nat.cast_add]
  simp [LocalPhase.node,jump,displacement,clockStep,h]

def layer (N : Shape) (p : XY n) (U : Field N) :=
  slide (displacement 7 N 1 p.2.val) (slide (displacement 7 N 0 p.1.val) U)

def foot (n l : ℕ) (p : (XY n × Fin n) × Slots 6) : Site (cube n) :=
  slotCopy 7 (tileLine n p.1,p.2) + clockStep _ l

lemma foot_inj (h : 0 < n) (l : ℕ) : Function.Injective (foot n l) := by
  intro p q e
  have u := slot_inj (r:=7) (m:=6) (by omega : 0 < 2*n) (by decide) (add_right_cancel e)
  exact Prod.ext (tile_inj n (congrArg Prod.fst u)) (by have g := congrArg Prod.snd u; exact g)

lemma layer_heat (U : Field (cube n)) (p : XY n) (j : Fin n) (l : ℕ) :
    LocalPhase.cost 6 (slide (LocalPhase.node _ (jump j.val l)) (layer _ p U)) =
      ∑ x : Slots 6, pointCost U (foot n l ((p,j),x)) := by
  have ad {N : Shape} (v x : Site N) : addr v x = x + v := rfl
  apply sum_congr rfl
  intro x _
  simp only [layer,jump_site,pointCost,face_slide,ad,foot,slotCopy,repeatSite]
  change (∑ i : Axis, loss (face U (atSlot _ x + (displacement 7 _ 2 j.val + clockStep _ l)
    + displacement 7 _ 1 p.2.val + displacement 7 _ 0 p.1.val) (i+1) (i+2))) = _
  have e : atSlot (cube n) x + (displacement 7 _ 2 j.val + clockStep _ l) +
      displacement 7 _ 1 p.2.val + displacement 7 _ 0 p.1.val =
      atSlot _ x + (displacement 7 _ 1 p.2.val + displacement 7 _ 0 p.1.val +
        displacement 7 _ 2 j.val) + clockStep _ l := by abel
  rw [e]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## Spending -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


def burn (n l : ℕ) (U : Field N) :=
  ∑ j : Fin n, LocalPhase.cost 6 (slide (LocalPhase.node N (jump j.val l)) U)

theorem spread_budget (h : 0 < n) (l : ℕ) (U : Field (cube n)) :
    ∑ p : XY n, burn n l (layer _ p U) ≤ energy U := by
  simp only [burn,layer_heat]
  rw [← Fintype.sum_prod_type' (fun p j => ∑ x : Slots 6, pointCost U (foot n l ((p,j),x))),
    ← Fintype.sum_prod_type' (fun y x => pointCost U (foot n l (y,x)))]
  rw [← sum_image (foot_inj h l).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => point_pos U i)

def depth (n : ℕ) := 16*n-1

def columns (n : ℕ) (f : Chart.Probe) :=
  expand (depth n) 2 1 (expand 7 0 (2*n) (expand 7 1 (2*n) f))

def Demands (n : ℕ) (β T : ℝ) (f : Chart.Probe) :=
  ∀ U : Field (cube n), f.f (input U) ≠ 0 →
    (n:ℝ)*T ≤ β * (burn n 0 U + burn n 7 U)

lemma open_line (U : Field (cube n)) (q : (columns n f).f (input U) ≠ 0) (p : XY n) :
    f.f (input (layer _ p U)) ≠ 0 := by
  have a := open_copy U q (j:=0) (by decide)
  have z : displacement (depth n) (cube n) 2 0 = 0 := by simp [displacement,Chart.span]
  have e : slide 0 U = U := by funext ⟨x,i⟩;change U (x+0,i) = _; rw [add_zero]
  rw [z,e] at a
  exact open_copy _ (open_copy U a p.1.isLt) p.2.isLt

theorem column_spending (b : 0 ≤ β) (h : 0 < n) (t : Demands n β T f)
    (U : Field (cube n)) (q : (columns n f).f (input U) ≠ 0) :
    2 * (n:ℝ)^3 * T ≤ β * energy U := by
  have y := sum_le_sum (s:=univ) (fun p _ => t _ (open_line U q p))
  simp only [sum_const,card_univ,XY,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← mul_sum,sum_add_distrib] at y
  have z := y.trans (mul_le_mul_of_nonneg_left
    (add_le_add (spread_budget h 0 U) (spread_budget h 7 U)) b)
  linarith only [z]


end YMCS.Marked.XJ.Match
end

/-! ## Terminal -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall
theorem heavy_column (h : 0 < n) {w : Field (cube n) → ℝ} (b : Continuous w)
    (g : ∀ U, 0 ≤ w U) (p : 0 ≤ β) (q : SingleMoment w (mass (cube n) w) (1/2) β (logRate C β (4*(2*n)))) {F : Chart.Probe} (t : Demands n β T F) :
    onBoard w (columns n F) ≤
      Real.exp (logRate C β (4*(2*n)) - (n:ℝ)^3*T) := by
  let V := cube n
  let f := columns n F
  let u := (n:ℝ)^3*T
  have a : Integrable (fun U => w U / mass V w * f.f (input U)) (prior V) :=
    (query V f).weight (int_real (b.div_const _))
  rw [sub_eq_neg_add,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.2 (Real.exp_pos (-u)).le)
  rw [← integral_const_mul]
  refine integral_mono a (q.1.const_mul _) ?_
  intro U
  change w U / mass V w * f.f (input U) ≤ Real.exp (-u) *
    (w U / mass V w * Real.exp (energyWeight (1/2) β U))
  rw [mul_left_comm (Real.exp (-u))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (g U) (integral_nonneg g))
  by_cases e : f.f (input U) = 0
  · rw [e]
    positivity
  refine (f.hi _).trans ?_
  rw [← Real.exp_add,Real.one_le_exp_iff]
  rw [add_comm,← sub_eq_add_neg]
  apply sub_nonneg.mpr
  unfold u energyWeight
  linarith only [column_spending p h t U e]



def fixedPrice (k : ℤ) (C : ℝ) := 64 * (512*Unpaired.tariff k + 8*C + 1)

theorem filled_column (p : 0 ≤ β) (k : ℤ) (h : 0 < n)
    (q : tiltedCube β C (4*(2*n)) (Torus.gauge β))
    (a : Real.log β ≤ (n:ℝ)^3) (t : Demands n β T f) :
    readout β k (cube n) (columns n f) ≤
      Real.exp ((n:ℝ)^3 * (fixedPrice k C - T)) := by
  unfold tiltedCube at q
  rw [← board_eq] at q
  have z := heavy_column h (gauge_continuous β) (fun U => (gauge_pos β U).le) p q t
  refine ((terminal_bound p k _ _).trans (mul_le_mul_of_nonneg_left z (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,cube,board_volume 7 (show 0 < 2*n by positivity),logRate,fixedPrice]
  push_cast
  linarith only [a,show 0 ≤ (n:ℝ)^3 by positivity]


end YMCS.Marked.XJ.Match
end

/-! ## Repeat -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


def boxWidth (n : ℕ) := Chart.span 15 n

lemma double_span (n : ℕ) : Chart.span 7 (2*n) = boxWidth n := by
  unfold boxWidth Chart.span
  ring

lemma full_span (h : 0 < n) : Chart.span (depth n) 1 = boxWidth n := by
  unfold boxWidth Chart.span depth
  omega

def footprint (n : ℕ) (f : Chart.Probe) :=
  block 7 0 f ∧ block 7 1 f ∧ block (depth n) 2 f

lemma next_spatial {d e : Axis} (h : block r d f) (w : e ≠ d) (k : ℕ) :
    block r d (expand 7 e k f) := by
  intro U V a
  have b (j : ℕ) (s : Bool) : f.f (view 7 j s e U) = f.f (view 7 j s e V) := by
    apply h
    intro x i p q
    have z : atRow 7 j s e x i d = x d := by simp [atRow,Ne.symm w]
    have u := a (atRow 7 j s e x i) i (z.le.trans p) (by simpa only [z] using q)
    simp only [view,u]
  simp only [expand,b]

lemma pillar_bound (b : 0 ≤ β) (k : ℤ) (h : 0 < n) (g : footprint n f)
    (a : boxWidth n ≤ s) (u₀ : boxWidth n ≤ u) (v₀ : boxWidth n ≤ v) :
    readout β k (dim s u v) f ^ (((2*(2*n))*(2*(2*n)))*2) ≤
    readout β k (cube n) (columns n f) * Real.exp
      (penalty β k s (boxWidth n) (boxWidth n) (boxWidth n) +
       2*(penalty β k u (boxWidth n) s (boxWidth n) +
         ((2*(2*n):ℕ):ℝ)*penalty β k v (boxWidth n) u s)) := by
  have c : 0 < 2*n := by omega
  have d := duplicate b k c g.1 g.2.1 (s:=s) (u:=u) (v:=v)
    (by rw [double_span];exact a) (by rw [double_span];exact u₀) (by rw [double_span];exact v₀)
  have r := next_spatial (next_spatial g.2.2 (by decide : (1:Axis) ≠ 2) (2*n))
    (by decide : (0:Axis) ≠ 2) (2*n)
  have t : 2*(depth n+1) ≤ boxWidth n := by unfold depth boxWidth Chart.span;omega
  have z := signed_step b k (i:=1) (by decide) r (m:=boxWidth n) (d:=boxWidth n)
    ((full_span h).trans_le a) t t
  rw [full_span h] at z
  rw [double_span] at d
  have x := Unpaired.chain (readout_nn β k (dim s u v) f) ((2*(2*n))*(2*(2*n))) (2*1) d z
  unfold cube board columns
  rw [double_span]
  simp only [Nat.mul_one,Nat.cast_ofNat] at x
  exact x


end YMCS.Marked.XJ.Match
end

/-! ## ColumnRate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


def overheat (k : ℤ) (C P Q R : ℝ) :=
  fixedPrice k C + 32 + |P| + 2*|Q| + 8*|R|

lemma charge_cube {p P : ℝ} (h : 1 ≤ T) (a : p ≤ |P|) : p ≤ T * |P| :=
  a.trans (le_mul_of_one_le_left (abs_nonneg _) h)

lemma root_pillar {P Q R x y p u v : ℝ} (h : 0 < n)
    (z : x^((2*(2*n))*(2*(2*n))*2) ≤ y * Real.exp (p + 2*(u + ((2*(2*n):ℕ):ℝ)*v)))
    (t : y ≤ Real.exp ((n:ℝ)^3 * (fixedPrice k C - overheat k C P Q R)))
    (a : p ≤ |P|) (b : u ≤ |Q|) (c : v ≤ |R|) :
    x ≤ Real.exp (-(n:ℝ)) := by
  apply le_of_pow_le_pow_left₀ (n:=((2*(2*n))*(2*(2*n))*2)) (by positivity) (Real.exp_pos _).le
  refine z.trans ((mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,overheat]
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have f := one_le_pow₀ g (n:=3)
  have m := mul_le_mul_of_nonneg_left (charge_cube (one_le_pow₀ g (n:=2)) c)
    (Nat.cast_nonneg (α:=ℝ) n)
  push_cast
  linarith only [m,charge_cube f a,charge_cube f b]

def RareColumns (β : ℝ) (k : ℤ) (N : Shape) (n : ℕ) (T : ℝ) :=
  ∀ f : Chart.Probe, footprint n f → Demands n β T f →
    readout β k N f ≤ Real.exp (-(n:ℝ))

theorem line_cost {P Q R : ℝ} (b : 0 ≤ β) (k : ℤ) (h : 0 < n)
    (q : tiltedCube β C (4*(2*n)) (Torus.gauge β)) (y : Real.log β ≤ (n:ℝ)^3)
    (a : boxWidth n ≤ s) (u₀ : boxWidth n ≤ u) (v₀ : boxWidth n ≤ v)
    (p : penalty β k s (boxWidth n) (boxWidth n) (boxWidth n) ≤ |P|)
    (u₁ : penalty β k u (boxWidth n) s (boxWidth n) ≤ |Q|)
    (v₁ : penalty β k v (boxWidth n) u s ≤ |R|) :
    RareColumns β k (dim s u v) n (overheat k C P Q R) := by
  intro f g t
  exact root_pillar h (pillar_bound b k h g a u₀ v₀) (filled_column b k h q y t) p u₁ v₁


end YMCS.Marked.XJ.Match
end

/-! ## RealColumns -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


variable {ρ δ : ℝ}

lemma bound_tilt {α : Type} {l : Filter α} {F : α → ℝ} {P : ℝ} (f : Tendsto F l (𝓝 P)) :
    ∀ᶠ i in l, F i ≤ |P+1| := by
  filter_upwards [f.eventually (gt_mem_nhds (by linarith : P < P+1))] with i h
  exact (le_of_lt h).trans (le_abs_self _)

theorem exponential_column (k : ℤ) (h : L ∈ sizes) (p : 0 < δ)
    (d : ∀ᶠ w : Mesh 1 in approach thermalNode L, ∀ t : Axis, boxWidth (blocks δ w) ≤ (w.sides t).val) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      RareColumns (beta 1 w.a) k w.sides (blocks δ w) T := by
  let S := physicalArm h 2
  let U := commonArm 15 L p
  obtain ⟨P,p₀⟩ := arm_limit S U U U (spacing L) k
  obtain ⟨Q,q₀⟩ := arm_limit (physicalArm h 0) U S U (spacing L) k
  obtain ⟨R,r₀⟩ := arm_limit (physicalArm h 1) U (physicalArm h 0) S (spacing L) k
  obtain ⟨C,b,c⟩ := cube_tilts 0
  have g : 0 < overheat k C (P+1) (Q+1) (R+1) := by
    have := Unpaired.tariff_nn k
    unfold overheat fixedPrice
    positivity
  refine ⟨_,g,?_⟩
  filter_upwards [d,bound_tilt p₀,bound_tilt q₀,bound_tilt r₀,log_fit (r:=id) (spacing L) p,
    (large_beta (r:=id) (spacing L)).eventually c]
    with w e a f z x y
  have m := blocks_pos δ w
  have l := line_cost (C:=C) (P:=P+1) (Q:=Q+1) (R:=R+1) (beta_pos w).le k m
    (y _ (by positivity)).1 x (e 2) (e 0) (e 1) a f z
  rw [identity_dim] at l
  exact l

lemma thin_columns (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      RareColumns (beta 1 w.a) k w.sides (blocks δ w) T ∧
        8*(blocks δ w:ℝ)*w.a ≤ ρ := by
  obtain ⟨δ,g,m⟩ := fits_arm h 15
  let x := min δ (ρ/16)
  have a : 0 < x := lt_min g (by positivity)
  have b : ∀ᶠ w : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      boxWidth (blocks x w) ≤ (w.sides t).val := by
    filter_upwards [m] with w z t
    apply le_trans _ (z t)
    exact span_mono 15 (Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_right (min_le_left ..) w.pos.le)) _)
  obtain ⟨T,t,u⟩ := exponential_column k h a b
  refine ⟨x,T,a,t,?_⟩
  have l := (block_length (r:=id) (spacing L) a).const_mul 8
  have e : 8*x < ρ := by linarith [show x ≤ ρ/16 from min_le_right ..]
  filter_upwards [u,l.eventually (gt_mem_nhds e)] with w y z
  refine ⟨y,?_⟩
  change 8*(w.a*(blocks x w:ℝ)) < ρ at z
  linarith


end YMCS.Marked.XJ.Match
end

/-! ## Stacked -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


def offsetRow (j : Rows n) := jump j.1.val (if j.2 then 7 else 0)
def stackRead (n : ℕ) (β : ℝ) (i : Signal N) (U : Input) :=
  ∑ j : Rows n, localTest β i (offsetRow j) U
def stripTop (n : ℕ) (β : ℝ) := 2*(n:ℝ)*(16*β)

lemma jump_fits (j : Rows n) : offsetRow j 2 + 7 ≤ depth n := by
  simp only [offsetRow,jump,Pi.single_eq_same,depth]
  split <;> omega

lemma stack_prop (w : Wide N) (b : 0 < β) (h : 0 < n) (i : Signal N) :
    StripTest (depth n) (stackRead n β i) (stripTop n β) := by
  have p (j : Rows n) := local_test w b i (jump_fits j)
  refine ⟨by unfold stripTop;positivity,fun U => ?_,fun U => ?_,?_,fun U V z => ?_⟩
  · rw [stackRead,map_sum]
    exact sum_congr rfl (fun j _ => (p j).real U)
  · refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => (p j).bound U)).trans_eq ?_)
    simp only [stripTop,sum_const,card_univ,Rows,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · exact Finset.measurable_sum _ fun j _ => (p j).meas
  exact sum_congr rfl (fun j _ => (p j).support U V z)

lemma stack_local (w : Wide N) (n : ℕ) (β : ℝ) (i : Signal N) (a : Axis) (d : a ≠ 2)
    (U V : Input) (g : ∀ (y : Chart.Index) (j : Axis), y a ≤ 7 → (j = a → y a < 7) →
      U (y,j) = V (y,j)) :
    stackRead n β i U = stackRead n β i V := by
  apply sum_congr rfl
  intro u _
  unfold localTest reading
  congr 1
  apply (i.heat w).1.localize
  intro x j t
  refine g (offsetRow u + fun l => (x l).val) j ?_ ?_ <;>
    simp only [Pi.add_apply,offsetRow,jump,Pi.single_eq_of_ne d,zero_add] <;>
    have := t a <;> omega

def fullSum (n : ℕ) (β : ℝ) (i : Signal N) (U : Field N) :=
  ∑ j : Rows n, reading β (hub N j) i U

lemma pull_stack (n : ℕ) (β : ℝ) (i : Signal N) (U : Field N) :
    stackRead n β i (input U) = fullSum n β i U := by
  apply sum_congr rfl
  intro j _
  have p : LocalPhase.node N (offsetRow j) = clockStep N
      (16*(j.1.val:ℤ)+(↑(if j.2 then 7 else 0 : ℕ):ℤ)) := by
    rw [offsetRow,jump_site,clock_add]
    have e : Chart.span 7 j.1.val = 16*j.1.val := by unfold Chart.span;ring
    simp only [displacement,e,clockStep,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      Int.cast_ofNat,Nat.cast_ofNat]
  rw [localTest,travel_input,unpack_input,shifted_reading,p]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## Charges -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


lemma observed_heat (w : Wide N) (b : 0 < β) (i : Signal N) (z : Chart.Index) (U : Field M) :
    ‖localTest β i z (input U)‖ ≤
      (32*β) * LocalPhase.cost 6 (slide (LocalPhase.node _ z) U) := by
  rw [localTest,travel_input,reading,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg b.le,
    show ‖(16:ℂ)‖ = (16:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left ((i.heat w).2 _) (by positivity : 0 ≤ 16*β)).trans_eq ?_
  rw [lift_cost w]
  ring

lemma stack_energy (w : Wide N) (b : 0 < β) (i : Signal N) (n : ℕ) (U : Field M) :
    ‖stackRead n β i (input U)‖ ≤ (32*β) * (burn n 0 U + burn n 7 U) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ =>
    observed_heat w b i (offsetRow j) U)).trans_eq ?_)
  simp only [Rows,Fintype.sum_prod_type,Fintype.sum_bool,offsetRow,Bool.false_eq_true,
    if_true,if_false,← mul_sum,sum_add_distrib,burn]
  ring

def lineCap (n : ℕ) (T : ℝ) := 32*(n:ℝ)*T

def excess (c : ℝ) (z : ℂ) := max (z.re^2-c^2) 0

lemma excess_nn (c : ℝ) (z : ℂ) : 0 ≤ excess c z := le_max_right _ _

def overflow (w : Wide N) (b : 0 < β) (h : 0 < n) (T : ℝ) (i : Signal N) : Chart.Probe where
  f U := excess (lineCap n T) (stackRead n β i U) / (stripTop n β)^2
  meas := by
    have c := Complex.continuous_re.measurable.comp (stack_prop w b h i).meas
    exact ((((c.pow_const 2).sub measurable_const).max measurable_const).div_const _)
  pos U := div_nonneg (excess_nn ..) (sq_nonneg _)
  hi U := by
    have y := (stack_prop w b h i).pos
    rw [div_le_one (by positivity),excess,max_le_iff]
    refine ⟨(sub_le_self _ (sq_nonneg _)).trans ?_,sq_nonneg _⟩
    exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans
      (((stack_prop w b h i).bound U).trans (le_abs_self _)))

lemma overflow_cost (w : Wide N) (b : 0 < β) (h : 0 < n) (i : Signal N) (T : ℝ) :
    Demands n β T (overflow w b h T i) := by
  intro U e
  have z : lineCap n T ≤ ‖stackRead n β i (input U)‖ := by
    by_contra! a
    have g := (Complex.abs_re_le_norm _).trans a.le
    have r := sq_le_sq.mpr (g.trans (le_abs_self _))
    exact e (by simp only [overflow,excess,max_eq_right (sub_nonpos.mpr r),zero_div])
  unfold lineCap at z
  linarith only [z.trans (stack_energy w b i n U)]

lemma overflow_blocks (w : Wide N) (b : 0 < β) (h : 0 < n) (i : Signal N) (T : ℝ) :
    footprint n (overflow w b h T i) := by
  refine ⟨fun U V g => ?_,fun U V g => ?_,fun U V g => ?_⟩
  · simp only [overflow,stack_local w n β i 0 (by decide) U V g]
  · simp only [overflow,stack_local w n β i 1 (by decide) U V g]
  simp only [overflow,(stack_prop w b h i).support U V g]


end YMCS.Marked.XJ.Match
end

/-! ## Unclip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


def limited (c : ℝ) (z : ℂ) : ℂ :=
  ↑(Real.sqrt (min (z.re^2) (c^2)))

lemma limit_cont (c : ℝ) : Continuous (limited c) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp ((Complex.continuous_re.pow 2).min continuous_const))

lemma limit_bound {c : ℝ} (p : 0 < c) (z : ℂ) : ‖limited c z‖ ≤ c := by
  rw [limited,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff.mpr ⟨p.le,min_le_right _ _⟩)

lemma remove_limit (c : ℝ) (z : ℂ) (h : conj z = z) :
    z*z - limited c z * limited c z = ↑(excess c z) := by
  have t : (z.re:ℂ) = z := by
    have v := congrArg Complex.im h
    rw [Complex.conj_im] at v
    exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)
  have a : min (z.re^2) (c^2) = z.re^2 - excess c z := by
    unfold excess
    rcases le_total (z.re^2) (c^2) with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonpos.mpr l),sub_zero]
    rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l)];ring
  rw [limited,← sq,← sq,← Complex.ofReal_pow,Real.sq_sqrt (le_min (sq_nonneg _) (sq_nonneg _)),a,
    Complex.ofReal_sub,Complex.ofReal_pow,t]
  ring

lemma full_real (n : ℕ) (β : ℝ) (i : Signal N) (U : Field N) :
    conj (fullSum n β i U) = fullSum n β i U := by simp only [fullSum,map_sum,real_reading]

lemma full_cont (n : ℕ) (β : ℝ) (i : Signal N) : Continuous (fullSum n β i) :=
  continuous_finsetSum _ (fun _ _ => reading_cont ..)

lemma full_tube (w : Wide N) (n : ℕ) (β : ℝ) (i : Signal N) :
    Tube 7 (fullSum n β i) := by
  intro a h U V g
  exact sum_congr rfl (fun _ _ => h_tube w β i _ a h U V g)

lemma overflow_read (w : Wide N) (b : 0 < β) (h : 0 < n) (i : Signal N) (T : ℝ) (k : ℤ) :
    let F := fullSum n β i
    let G := limited (lineCap n T) ∘ F
    ‖pairRead β k F F - pairRead β k G G‖ =
      (stripTop n β)^2 * readout β k N (overflow w b h T i) := by
  have a := full_cont n β i
  have t := (limit_cont (lineCap n T)).comp a
  have m := (stack_prop w b h i).pos
  dsimp only
  erw [pairRead,pairRead,lin_sub β k (a.mul a) (t.mul t)]
  simp only [Pi.mul_apply,Function.comp_apply,remove_limit _ _ (full_real ..),readout,overflow,pull_stack,
    Complex.ofReal_div,Complex.ofReal_pow]
  simp only [div_eq_inv_mul,expect_factor,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg m.le,← mul_assoc,mul_inv_cancel₀ (by positivity : (stripTop n β)^2 ≠ 0),
    one_mul]


end YMCS.Marked.XJ.Match
end

/-! ## Endpoint -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


lemma whole_lower (w : Wide N) (b : 0 < β) (h : 0 < n) (p : 0 < T)
    (s : SquareProbe β k N 7 C) (z : RareColumns β k N n T) (i : Signal N) :
    let F := fullSum n β i;
    -(C * (lineCap n T)^2) - (stripTop n β)^2 * Real.exp (-(n:ℝ)) ≤
      (pairRead β k F F).re := by
  let F := fullSum n β i
  let G := limited (lineCap n T) ∘ F
  have l : 0 < lineCap n T := by unfold lineCap; positivity
  have m : Tube 7 G := by
    intro a g U V r
    exact congrArg (limited _) (full_tube w n β i a g U V r)
  have g := column_lower b.le s ((limit_cont _).comp (full_cont n β i)) l
    (fun _ => limit_bound l _) m (fun _ => Complex.conj_ofReal _)
  have v := z _ (overflow_blocks w b h i T) (overflow_cost w b h i T)
  have t := Complex.re_le_norm (pairRead β k G G - pairRead β k F F)
  rw [Complex.sub_re,norm_sub_rev,overflow_read w b h i T k] at t
  change -(C * (lineCap n T)^2) ≤ (pairRead β k G G).re at g
  dsimp only
  change -(C * (lineCap n T)^2) - _ ≤ (pairRead β k F F).re
  linarith only [g,t,mul_le_mul_of_nonneg_left v (sq_nonneg (stripTop n β))]

lemma whole_upper (n : ℕ) (β : ℝ) (k : ℤ) (i : Signal N) :
    (pairRead β k (fullSum n β i) (fullSum n β i)).re =
      ∑ u : Rows n, ∑ v : Rows n, hpair β k i (hub N u) (hub N v) := by
  let A := fun u : Rows n => reading β (hub N u) i
  have g (u : Rows n) : Continuous (A u) := reading_cont ..
  change (pairRead β k (fun U => ∑ j, A j U) (fun U => ∑ j, A j U)).re = _
  have a : Continuous (fun U => ∑ j, A j U) := full_cont ..
  rw [pair_sum β k g a,Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [pair_swap,pair_sum β k g (g u),Complex.re_sum]
  exact sum_congr rfl fun v _ => congrArg Complex.re (pair_swap β k (A v) (A u))

theorem sharp_finite (e : (N 2).val = Plane.gap r 0) (i : Signal N) (b : 0 < β)
    (w : Wide N) (t : AllPairs N β k B) (s : SquareProbe β k N 7 C)
    (z : RareColumns β k N n T) (h : 0 < n) (p : 0 < T)
    (room : LinkRP.margin (r+1) (8*n) x) :
    normRP β k (reading β x i)^2 ≤ B/n + 512*C*T^2 + 512*β^2 * Real.exp (-(n:ℝ)) := by
  have v := whole_lower w b h p s z i
  dsimp only at v
  rw [whole_upper,lineCap,stripTop] at v
  have y := v.trans (rows_sum e i b.le k room t)
  have a : 0 < (n:ℝ) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)^2)
  rw [mul_add,mul_add,show (n:ℝ)^2*(B/n) = n*B by field_simp]
  linarith only [y]


end YMCS.Marked.XJ.Match
end

/-! ## ExactRate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Vacuum.Comparison
variable {M : Shape} {f : Chart.Probe} {l u v s : ℕ} {B C T : ℝ}


variable {ρ δ : ℝ}

lemma exp_third (n : ℕ) : (n:ℝ)^3 * Real.exp (-(n:ℝ)) ≤ 27 := by
  have t : (n:ℝ)/3 ≤ Real.exp (n/3) := by linarith [Real.add_one_le_exp ((n:ℝ)/3)]
  have y := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)/3) t 3
  rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*((n:ℝ)/3) = n by norm_num;ring] at y
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma endpoint_arith (b : 0 ≤ B) (p : 0 < a) (t : 0 < δ) (h : 0 < n)
    (l : δ ≤ (n:ℝ)*a) (C T : ℝ) :
    B/n + 512*(C*a)*T^2 + 512*(beta 1 a)^2 * Real.exp (-(n:ℝ)) ≤
      (B/δ + 512*C*T^2 + 512*16*27/δ^3) * a := by
  have y : 0 < (n:ℝ) := by exact_mod_cast h
  have d : B/n ≤ B/δ * a := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ y t]
    linarith only [mul_le_mul_of_nonneg_left l b]
  have u : δ^3 * Real.exp (-(n:ℝ)) ≤ 27 * a^3 := by
    have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le l 3) (Real.exp_pos (-(n:ℝ))).le
    rw [mul_pow,mul_right_comm] at g
    exact g.trans (mul_le_mul_of_nonneg_right (exp_third n) (by positivity))
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add d (le_of_eq (by ring))) ?_
  unfold beta
  field_simp
  linarith only [u]

/-- Endpoint estimate. No epsilon loss in the power, no logarithm, no
clipping of individual readings. The constant is uniform in the signal. -/
theorem linear_amplitude (k : ℤ) (h : L ∈ sizes) (l : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 → ρ ≤ (d:ℝ)*w.a →
      ∀ z : Site w.sides, LinkRP.margin (r+1) d z →
      ∀ i : Signal w.sides,
        normRP (beta 1 w.a) k (reading (beta 1 w.a) z i)^2 ≤ K * w.a := by
  obtain ⟨B,j,u⟩ := signal_budget k h
  obtain ⟨C,f,v⟩ := column_unit k h 7
  obtain ⟨δ,T,g,p,t⟩ := thin_columns k h l
  refine ⟨B/δ + 512*C*T^2 + 512*16*27/δ^3,by positivity,?_⟩
  filter_upwards [u,v,t,wide_eventually h] with w a b c big r d e m x r₀ i
  have z := le_of_mul_le_mul_right (c.2.trans m) w.pos
  have y : 8*blocks δ w ≤ d := by exact_mod_cast z
  have q := blocks_pos δ w
  exact (sharp_finite e i (beta_pos w) big a b c.1 q p
    (by unfold LinkRP.margin at r₀ ⊢;omega : LinkRP.margin (r+1) (8*blocks δ w) x)).trans
      (endpoint_arith j w.pos g q (block_inside w δ) C T)


end YMCS.Marked.XJ.Match
end

/-! ## Spatial -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {s : Side}

lemma reflect_contract (u : i ≠ 2) (v : j ≠ 2) (x : Site N) (U : Field N) :
    contract x i j (reflectField U) = -contract (reflectSite x) i j U := by
  have h : A x j (reflectField U) = -A (reflectSite x) j U := by
    simp only [A,reflectField,clover_mirror,if_neg v,rev_clover,smul_neg,reflectSite]
  rw [contract,contract,← sum_neg_distrib]
  refine Fintype.sum_equiv (fanPerm i) _ _ fun z => ?_
  rw [h,fan_time u,vector,vector,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re]
  ring

lemma flip_strip {l : Bool} (u : i ≠ 2) (v : perpendicular i (some l) ≠ 2) :
    cross i l = 2 := by
  fin_cases i <;> cases l <;> first | rfl | exact False.elim (u rfl) | exact False.elim (v rfl)

lemma reflect_flux (u : i ≠ 2) (v : perpendicular i s ≠ 2) (x : Site N) (U : Field N) :
    flux x i s (reflectField U) = -flux (reflectSite x) i s U := by
  cases s with
  | none => simp [flux,stripe]
  | some l =>
    have a (t : Bool) : fanPerm i (l,t) = (l,!t) := by
      simp [fanPerm,flipCorner,Half.flip,flip_strip u v]
    simp only [flux,stripe,fan_time u,a,Bool.not_not]
    ring

lemma reflect_ward (u : i ≠ 2) (v : perpendicular i s ≠ 2)
    (β : ℝ) (x : Site N) (U : Field N) :
    (LeafTest.ward β i s).value x (reflectField U) =
      -(LeafTest.ward β i s).value (reflectSite x) U := by
  simp only [LeafTest.ward,LeafTest.response,reflect_contract u v,reflect_flux u v,
    ← Complex.ofReal_neg]
  congr 1
  ring

lemma chip_eq (b : 1 ≤ β) (x : Site N) (i : Axis) (s : Side) (U : Field N) :
    chip x (classic b i s) U =
      (LeafTest.ward β i s).value x U / ((β:ℂ)*300) := by
  change _ = LeafTest.response β i s x U / _
  rw [LeafTest.response,← classic_value b,chip,linearMark]
  have v := Complex.ofReal_ne_zero.mpr (show 0 < β by linarith).ne'
  field_simp

def spatialSignal (N : Shape) (b : 1 ≤ β) (u : i ≠ 2) (v : perpendicular i s ≠ 2) :
    Signal N where
  bare x := chip x (classic b i s)
  cont x := (Complex.continuous_ofReal.comp (signal_cont _ _)).div_const _
  shift x v U := by rw [chip_eq,chip_eq,LeafTest.shift]
  real x U := by simp only [chip,map_div₀,Complex.conj_ofReal,map_ofNat]
  odd x U := by rw [chip_eq,chip_eq,reflect_ward u v,neg_div]
  dep x U V h := by rw [chip_eq,chip_eq,LeafTest.localize _ x x U V h]
  heat w := chip_heat w _



lemma ward_read (b : 1 ≤ β) (u : i ≠ 2) (v : perpendicular i s ≠ 2) (x : Site N) :
    (LeafTest.ward β i s).value x =
      fun U => ((300:ℂ)/16) * reading β x (spatialSignal N b u v) U := by
  funext U
  simp only [reading,spatialSignal,chip_eq]
  have z := Complex.ofReal_ne_zero.mpr (show 0 < β by linarith).ne'
  field_simp


end YMCS.Marked.XJ.Match
end

/-! ## Panel -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ρ B K : ℝ} {w : Mesh 1}
open LeafTest

structure Panel (k : ℤ) (ρ K B : ℝ) (w : Mesh 1) : Prop where
  fine : w.a ≤ 1
  raw : Pairs (shortShape ρ w) (beta 1 w.a) k B
  line : ∀ i : Signal (shortShape ρ w), normRP (beta 1 w.a) k
    (reading (beta 1 w.a) (edge (shortShape ρ w) (blocks ρ w)) i)^2 ≤ K*w.a

theorem panels (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      Panel k ρ K B w := by
  let A := doubleArm L p
  let U := physicalArm h 0
  let V := physicalArm h 1
  have z := rect_pos A U V
  have v := rect_limit A U V (spacing L)
  obtain ⟨K,a,u⟩ := linear_amplitude k z p
  obtain ⟨B,b,t⟩ := pair_budget k z
  refine ⟨K,B,a,b,?_⟩
  filter_upwards [v.eventually u,v.eventually t,(spacing L).eventually (gt_mem_nhds zero_lt_one)]
    with w e f g
  refine ⟨g.le,f,?_⟩
  have m : (shortShape ρ w 2).val = Plane.gap (2*blocks ρ w+7) 0 := paired_panel ..
  have o : LinkRP.margin (2*blocks ρ w+8) (blocks ρ w)
      (edge (shortShape ρ w) (blocks ρ w)) := by
    have s := LeafTest.edge_room (N:=shortShape ρ w) (d:=blocks ρ w) (paired_time ..)
    unfold LinkRP.margin at s ⊢;omega
  exact e _ _ m (block_inside w ρ) _ o

lemma small_step (f : w.a ≤ 1) : 1 ≤ beta 1 w.a := by
  rw [beta,mul_one,le_div_iff₀ w.pos]
  linarith

lemma edge_cut (ρ : ℝ) (w : Mesh 1) :
    Cut (shortShape ρ w) (2*blocks ρ w+8) := panel_cut (paired_panel ..)

lemma edge_margin (ρ : ℝ) (w : Mesh 1) :
    LinkRP.margin (2*blocks ρ w+8) 2 (edge (shortShape ρ w) (blocks ρ w)) := by
  have s := LeafTest.edge_room (N:=shortShape ρ w) (d:=blocks ρ w) (paired_time ..)
  unfold LinkRP.margin at s ⊢;omega

lemma sharp_center (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) :
    sharpAt k ρ w A ≤ normRP (beta 1 w.a) k (A.value (edge (shortShape ρ w) (blocks ρ w))) :=
  contract_center (beta_pos w).le k (A.supported (edge_cut ρ w) (edge_margin ρ w))

lemma sharp_sub (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A B : LeafTest) :
    sharpAt k ρ w (A.sub B) ≤ sharpAt k ρ w A + sharpAt k ρ w B := by
  unfold sharpAt size
  rw [center_sub]
  exact norm_difference (beta_pos w).le k (A.edge_safe _ _ (paired_time ..) (edge_cut _ _))
    (B.edge_safe _ _ (paired_time ..) (edge_cut _ _))

lemma sharp_scale (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A : LeafTest) (z : ℂ) :
    sharpAt k ρ w (A.scale z) = ‖z‖ * sharpAt k ρ w A := by
  unfold sharpAt size
  rw [center_scale,normRP_mul]


end YMCS.Marked.XJ.Match
end

/-! ## LegRates -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open LeafTest
variable {ρ B K : ℝ} {w : Mesh 1}

def rawGap (β : ℝ) (k : ℤ) (p : Detector) :=
  (LeafTest.ward β p.dir p.side).sub ((cloverAt β p.label).scale (anomaly k / (β:ℂ)))

lemma rawGap_diag (b : 0 < β) (x : Site N) (k : ℤ) (i : Axis) :
    (rawGap β k (diagonal i)).centered β k x = errorAt β k x i := by
  rw [rawGap,center_sub,center_scale,mismatch b]
  simp only [LeafTest.diagonal,LeafTest.centered,ward_diag]
  rfl

def Spatial (p : Detector) := p.dir ≠ 2 ∧ perpendicular p.dir p.side ≠ 2

namespace Panel

variable (t : Panel k ρ K B w)
include t

lemma raw_clover (p : Label) :
    sharpAt k ρ w (cloverAt (beta 1 w.a) p) ≤ Real.sqrt B := by
  have a := t.raw.allY_centered (beta_pos w).le (edge_cut ρ w) (d:=2) le_rfl p _ (edge_margin ρ w)
  exact Real.le_sqrt_of_sq_le a

lemma shear (g : 0 ≤ K) (p : Label) (v : parity 2 p = -1) :
    sharpAt k ρ w (cloverAt (beta 1 w.a) p) ≤ Real.sqrt K * Real.sqrt w.a := by
  refine (sharp_center ..).trans ?_
  have y := t.line (ySignal _ p v)
  rw [y_read] at y
  rw [← Real.sqrt_mul g]
  exact Real.le_sqrt_of_sq_le y

lemma ward_bound (g : 0 ≤ K) (p : Detector) (l : Spatial p) :
    sharpAt k ρ w (LeafTest.ward (beta 1 w.a) p.dir p.side) ≤
      (‖(300:ℂ)/16‖ * Real.sqrt K) * Real.sqrt w.a := by
  refine (sharp_center ..).trans ?_
  rw [ward_read (small_step t.fine) l.1 l.2,normRP_mul,mul_assoc,← Real.sqrt_mul g]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (t.line _)) (norm_nonneg _)

lemma gap_bound (g : 0 ≤ K) (p : Detector) (l : Spatial p) :
    sharpAt k ρ w (rawGap (beta 1 w.a) k p) ≤
      (‖(300:ℂ)/16‖ * Real.sqrt K + (‖anomaly k‖/4)*Real.sqrt B) * Real.sqrt w.a := by
  refine (sharp_sub k ρ w (LeafTest.ward _ p.dir p.side) _).trans ?_
  rw [add_mul]
  refine add_le_add (t.ward_bound g p l) ?_
  rw [sharp_scale,norm_div,Complex.norm_real,Real.norm_of_nonneg (beta_pos w).le]
  have u : w.a ≤ Real.sqrt w.a :=
    Real.le_sqrt_of_sq_le (by rw [sq];exact mul_le_of_le_one_right w.pos.le t.fine)
  refine (mul_le_mul_of_nonneg_left (t.raw_clover p.label)
    (div_nonneg (norm_nonneg _) (beta_pos w).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by positivity))
  rw [beta,mul_one,div_div_eq_mul_div]
  exact le_of_eq (by ring)

end Panel


end YMCS.Marked.XJ.Match
end

/-! ## Mixture -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


open LeafTest

/-- Each entry is already a complete raw scalar. The scale of a
product is counted per insertion. -/
inductive Entry
  | clover (p : Label)
  | current (p : Detector) (h : Spatial p)
  | mismatch (p : Detector) (h : Spatial p)

namespace Entry

def test (β : ℝ) (k : ℤ) : Entry → LeafTest
  | .clover p => cloverAt β p
  | .current p _ => LeafTest.ward β p.dir p.side
  | .mismatch p _ => rawGap β k p

def gain : Entry → Bool
  | .clover p => decide (parity 2 p = -1)
  | .current .. | .mismatch .. => true

def rate (a : ℝ) (j : Entry) := if j.gain then Real.sqrt a else 1

lemma rate_pos (p : 0 < a) (j : Entry) : 0 < rate a j := by
  unfold rate;split <;> positivity

def allowance (k : ℤ) (K B : ℝ) :=
  Real.sqrt B + Real.sqrt K + (‖(300:ℂ)/16‖ * Real.sqrt K + (‖anomaly k‖/4)*Real.sqrt B)

lemma allowance_nn (k : ℤ) (K B : ℝ) : 0 ≤ allowance k K B := by unfold allowance; positivity

variable {K B ρ : ℝ} {w : Mesh 1}

lemma bound (g : 0 ≤ K) (t : Panel k ρ K B w) (j : Entry) :
    sharpAt k ρ w (test (beta 1 w.a) k j) ≤ allowance k K B * rate w.a j := by
  have v : 0 ≤ ‖(300:ℂ)/16‖ * Real.sqrt K := by positivity
  have y : 0 ≤ (‖anomaly k‖/4)*Real.sqrt B := by positivity
  have l := Real.sqrt_nonneg K
  have u := Real.sqrt_nonneg B
  cases j with
  | clover p =>
    by_cases z : parity 2 p = -1
    · simp only [test,rate,gain,z,decide_true,if_true]
      exact (t.shear g p z).trans (mul_le_mul_of_nonneg_right
        (by unfold allowance;linarith) (Real.sqrt_nonneg _))
    simp only [test,rate,gain,decide_eq_false z,Bool.false_eq_true,if_false,mul_one]
    exact (t.raw_clover p).trans (by unfold allowance;linarith)
  | current p h =>
    exact (t.ward_bound g p h).trans (mul_le_mul_of_nonneg_right
      (by unfold allowance; linarith) (Real.sqrt_nonneg _))
  | mismatch p h =>
    exact (t.gap_bound g p h).trans (mul_le_mul_of_nonneg_right
      (by unfold allowance;linarith) (Real.sqrt_nonneg _))

end Entry


end YMCS.Marked.XJ.Match
end

/-! ## ManyRates -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


variable {ρ : ℝ} {ι : Type}

def rawMoment (k : ℤ) (w : Mesh 1) (S : Finset ι) (x : ι → Site w.sides) (J : ι → Entry) :=
  trial k w S x (fun i => Entry.test (beta 1 w.a) k (J i))

def paidCount (S : Finset ι) (J : ι → Entry) :=
  (S.filter fun i => (J i).gain).card

lemma rate_product (S : Finset ι) (J : ι → Entry) (a : ℝ) :
    ∏ j ∈ S, Entry.rate a (J j) = (Real.sqrt a)^(paidCount S J) := by
  simp only [Entry.rate,← prod_filter,prod_const,paidCount]

/-- Any mix of ordinary clovers, spatial current contractions, and raw
anomaly discrepancies. Every current, discrepancy and time-odd clover
gives a factor of sqrt a, on measured tori of either time parity. -/
theorem mixed_orders (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), TimeClear (blocks ρ w) S x →
      ∀ J : ι → Entry, ‖rawMoment k w S x J‖ ≤ C^S.card * (Real.sqrt w.a)^(paidCount S J) := by
  obtain ⟨K,B,a,_,t⟩ := panels k h p
  obtain ⟨C,c,r⟩ := reduce_all k h p
  refine ⟨C * Entry.allowance k K B,mul_nonneg c (Entry.allowance_nn ..),?_⟩
  filter_upwards [r,t] with w v u α S x y J
  refine (v _ _ x y (fun i => Entry.test (beta 1 w.a) k (J i))).trans ?_
  apply le_trans (b:=∏ i ∈ S, C * (Entry.allowance k K B * Entry.rate w.a (J i)))
  · exact prod_le_prod (fun _ _ => mul_nonneg c (Real.sqrt_nonneg _))
      (fun i _ => mul_le_mul_of_nonneg_left (Entry.bound a u (J i)) c)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,rate_product,mul_pow,mul_assoc]


end YMCS.Marked.XJ.Match
end

/-! ## Motion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


/-- A moving configuration on a fixed mesh family, with independent lifts. -/
structure Marks (w : α → Mesh 1) (n : ℕ) where
  loc : ∀ u, Fin n → Site (w u).sides
  wind : α → Fin n → Axis → ℤ

namespace Marks
variable (x : Marks w n)

def obs (u : α) : Observation 1 n := ⟨w u,x.loc u,x.wind u⟩
def Approaches (H : Filter α) (X : Samples n) :=
  Tendsto x.obs H (approach fieldNode X)

lemma thermal (t : x.Approaches H X) : Tendsto w H (approach thermalNode X.1) := by
  have a := tendsto_comap_iff.mp t
  exact tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds a.snd_nhds.fst_nhds)

lemma sample_at (t : x.Approaches H X) (i : Fin n) (j : Axis) :
    Tendsto (fun u => (((x.loc u i j).val:ℝ) / ((w u).sides j).val + x.wind u i j)) H
      (𝓝 (X.2 i j)) := by
  have a := (tendsto_comap_iff.mp t).snd_nhds.snd_nhds
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a i) j

end Marks

lemma period_at (v : Tendsto w H (approach thermalNode L)) (j : Axis) :
    Tendsto (fun u => (w u).a * ((w u).sides j).val) H (𝓝 (L j)) :=
  tendsto_pi_nhds.mp (tendsto_comap_iff.mp v).snd_nhds j

def ticks (w : Mesh 1) (t : ℝ) := ⌊t * ((w.sides 2).val:ℝ)⌋₊

lemma ticks_limit (v : Tendsto w H (approach thermalNode L)) {t : ℝ} (b : 0 ≤ t) :
    Tendsto (fun u => (w u).a * (ticks (w u) t:ℝ)) H (𝓝 (t * L 2)) := by
  have z := (spacing L).comp v
  have c := (period_at v 2).const_mul t
  have h := c.sub z
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h c ?_ ?_
  · intro u
    have g := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (t*((w u).sides 2).val)) (w u).pos
    simp only [Function.comp_apply,ticks]
    linarith only [g]
  intro u
  unfold ticks
  have g := mul_le_mul_of_nonneg_left (Nat.floor_le
    (show 0 ≤ t*((w u).sides 2).val by positivity)) (w u).pos.le
  linarith only [g]

def phaseOf (X : Samples n) (i : Fin n) := Int.fract (X.2 i 2)

namespace Marks
variable (x : Marks w n)

def clockIndex (X : Samples n) (u : α) (i : Fin n) : ℤ :=
  ((x.loc u i 2).val:ℤ) + (x.wind u i 2 - ⌊X.2 i 2⌋) * ((w u).sides 2).val

lemma clock_limit (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * (x.clockIndex X u i:ℝ)) H (𝓝 (phaseOf X i * X.1 2)) := by
  have z := ((x.sample_at t i 2).sub_const (⌊X.2 i 2⌋:ℝ)).mul (period_at (x.thermal t) 2)
  refine z.congr fun u => ?_
  have g : 0 < (((w u).sides 2).val:ℝ) := Nat.cast_pos.mpr ((w u).sides 2).pos
  unfold clockIndex
  push_cast
  field_simp
  ring

end Marks


end YMCS.Marked.XJ.Match
end

/-! ## Schedule -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def phases (X : Samples n) : Finset ℝ := univ.image (phaseOf X)

lemma contains_phase (X : Samples n) (i : Fin n) : phaseOf X i ∈ phases X :=
  mem_image_of_mem _ (mem_univ _)

lemma phase_range {t : ℝ} (h : t ∈ phases X) : 0 ≤ t ∧ t < 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

def landing (w : Mesh 1) (t : ℝ) := ticks w t + 1

def IsSplit (X : Samples n) (ρ : ℝ) :=
  (∀ t ∈ phases X, t * X.1 2 + 4*ρ < X.1 2) ∧
    ∀ t ∈ phases X, ∀ s ∈ phases X, t < s → t * X.1 2 + 2*ρ < s * X.1 2

lemma choose_split (h : X.1 ∈ sizes) : ∃ ρ : ℝ, 0 < ρ ∧ IsSplit X ρ := by
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have u : ∀ᶠ ρ in 𝓝[>] (0:ℝ), IsSplit X ρ := by
    unfold IsSplit
    refine Eventually.and ?_ ?_
    · rw [eventually_all_finset]
      intro t b
      have g : t * X.1 2 + 4*0 < X.1 2 := by
        linarith only [mul_lt_mul_of_pos_right (phase_range b).2 (h 2)]
      exact ((hz.const_mul 4).const_add _).eventually (gt_mem_nhds g)
    rw [eventually_all_finset]
    intro t a
    rw [eventually_all_finset]
    intro s b
    by_cases v : t < s
    · have g : t * X.1 2 + 2*0 < s * X.1 2 := by
        linarith only [mul_lt_mul_of_pos_right v (h 2)]
      exact (((hz.const_mul 2).const_add _).eventually (gt_mem_nhds g)).mono fun _ y _ => y
    exact Eventually.of_forall fun _ e => False.elim (v e)
  have a : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  exact (a.and u).exists

lemma landing_limit (v : Tendsto w H (approach thermalNode X.1)) {t : ℝ} (a : t ∈ phases X) :
    Tendsto (fun u => (w u).a * (landing (w u) t:ℝ)) H (𝓝 (t * X.1 2)) := by
  have z := (ticks_limit v (phase_range a).1).add ((spacing X.1).comp v)
  rw [add_zero] at z
  exact z.congr fun u => by simp only [landing,Function.comp_apply,Nat.cast_add,Nat.cast_one,mul_add,mul_one]


end YMCS.Marked.XJ.Match
end

/-! ## Arrange -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def Fits (X : Samples n) (ρ : ℝ) (w : Mesh 1) :=
  Ordered (phases X) (landing w) (fun _ => width (blocks ρ w)) (lengthT w - 2*blocks ρ w)

lemma block_limit (p : 0 < ρ) (v : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun u => (w u).a * (blocks ρ (w u):ℝ)) H (𝓝 ρ) :=
  block_length ((spacing L).comp v) p

lemma fits_limit (p : 0 < ρ) (h : IsSplit X ρ) (v : Tendsto w H (approach thermalNode X.1)) :
    ∀ᶠ u in H, Fits X ρ (w u) := by
  have l := (block_limit p v).const_mul 2
  have c : Tendsto (fun u => (w u).a * (width (blocks ρ (w u)):ℝ)) H (𝓝 (2*ρ)) := by
    have z := l.add (((spacing X.1).comp v).mul_const 9)
    rw [zero_mul,add_zero] at z
    exact z.congr fun u => by simp only [Function.comp_apply,width];push_cast;ring
  have b : ∀ᶠ u in H, ∀ t ∈ phases X, 0 < landing (w u) t ∧
      landing (w u) t + width (blocks ρ (w u)) ≤ lengthT (w u) - 2*blocks ρ (w u) := by
    rw [eventually_all_finset]
    intro t a
    filter_upwards [(((landing_limit v a).add c).add l).eventually_lt
      (period_at v 2) (by linarith only [h.1 t a])] with u g
    refine ⟨Nat.succ_pos _,Nat.le_sub_of_add_le ?_⟩
    have y : (landing (w u) t:ℝ) + width (blocks ρ (w u)) + 2*(blocks ρ (w u):ℝ) ≤
        lengthT (w u) := by
      apply le_of_mul_le_mul_left _ (w u).pos
      unfold lengthT
      linarith only [g]
    exact_mod_cast y
  have d : ∀ᶠ u in H, ∀ t ∈ phases X, ∀ s ∈ phases X, t < s →
      landing (w u) t + width (blocks ρ (w u)) ≤ landing (w u) s := by
    rw [eventually_all_finset]
    intro t a
    rw [eventually_all_finset]
    intro s j
    by_cases q : t < s
    · filter_upwards [((landing_limit v a).add c).eventually_lt
        (landing_limit v j) (h.2 t a s j q)] with u g _
      have y : (landing (w u) t:ℝ) + width (blocks ρ (w u)) ≤ landing (w u) s := by
        apply le_of_mul_le_mul_left _ (w u).pos
        linarith only [g]
      exact_mod_cast y
    exact Eventually.of_forall fun _ e => False.elim (q e)
  filter_upwards [b,d] with u g m
  refine ⟨g,fun t a s j e l => ?_⟩
  rcases lt_or_gt_of_ne e with o|o
  · exact m t a s j o
  have z := m s j t a o
  unfold width at *
  omega


end YMCS.Marked.XJ.Match
end

/-! ## PortTime -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


namespace Marks
variable (x : Marks w n)

def tickShift (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n) : ℤ :=
  (blocks ρ (w u):ℤ) + x.clockIndex X u i - ticks (w u) (phaseOf X i)

def positions (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n) : Chart.Index :=
  offsets (x.tickShift X ρ u i).toNat (x.loc u i)

lemma time_index (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n) :
    x.positions X ρ u i 2 = (x.tickShift X ρ u i).toNat := by simp [positions,offsets]

lemma tick_limit (p : 0 < ρ) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * (x.tickShift X ρ u i:ℝ)) H (𝓝 ρ) := by
  have a := x.thermal t
  have g := ((block_limit p a).add (x.clock_limit t i)).sub
    (ticks_limit a (show 0 ≤ phaseOf X i from Int.fract_nonneg _))
  rw [add_sub_cancel_right] at g
  exact g.congr fun u => by unfold tickShift; push_cast;ring

lemma time_valid (p : 0 < ρ) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ i, 0 ≤ x.tickShift X ρ u i ∧
      x.positions X ρ u i 2 ≤ 2*blocks ρ (w u) := by
  rw [eventually_all]
  intro i
  have a := x.tick_limit p t i
  filter_upwards [a.eventually (lt_mem_nhds p),
    a.eventually_lt ((block_limit p (x.thermal t)).const_mul 2) (by linarith)]
    with u b c
  have v : 0 ≤ (x.tickShift X ρ u i:ℝ) :=
    nonneg_of_mul_nonneg_right b.le (w u).pos
  have l : (x.tickShift X ρ u i:ℝ) ≤ 2*(blocks ρ (w u):ℝ) := by
    apply le_of_mul_le_mul_left _ (w u).pos
    linarith only [c]
  have m : x.tickShift X ρ u i ≤ 2*(blocks ρ (w u):ℤ) := by exact_mod_cast l
  rw [time_index]
  exact ⟨by exact_mod_cast v,by omega⟩

lemma address_eq (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n)
    (v : 0 ≤ x.tickShift X ρ u i) :
    addressed (w u).sides (landing (w u) (phaseOf X i)) (x.positions X ρ u i) =
    x.loc u i + clockStep (w u).sides ((blocks ρ (w u):ℤ)+4) := by
  funext j
  by_cases b : j = 2
  · subst j
    have h := congrArg (Int.cast : ℤ → ZMod ((w u).sides 2).val) (Int.toNat_of_nonneg v)
    simp only [tickShift,clockIndex,Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,add_zero] at h
    simp only [addressed,Pi.add_apply,LocalPhase.node,Unpaired.advance,if_true,pivot,
      time_index,tickShift,clockIndex,h,clockStep,Pi.single_eq_same,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
      landing,Nat.cast_add,Nat.cast_one]
    ring
  simp only [addressed,Pi.add_apply,LocalPhase.node,Unpaired.advance,if_neg b,positions,
    offsets,Pi.sub_apply,ZMod.natCast_zmod_val,add_sub_cancel,clockStep,Pi.single_eq_of_ne b,
    add_zero]

end Marks


end YMCS.Marked.XJ.Match
end

/-! ## Auxiliary -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def auxiliary (h : L ∈ sizes) (p : 0 < ρ) :=
  rectangle (doubleArm L p) (physicalArm h 0) (physicalArm h 1)

def dimensions (h : L ∈ sizes) (p : 0 < ρ) :=
  rect_size (doubleArm L p) (physicalArm h 0) (physicalArm h 1)

lemma shorter (h : L ∈ sizes) (p : 0 < ρ) (v : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun u => auxiliary h p (w u)) H (approach thermalNode (dimensions h p)) :=
  (rect_limit (doubleArm L p) (physicalArm h 0) (physicalArm h 1) (spacing L)).comp v

lemma shorter_pos (h : L ∈ sizes) (p : 0 < ρ) : dimensions h p ∈ sizes :=
  rect_pos (doubleArm L p) (physicalArm h 0) (physicalArm h 1)

lemma shorter_time (h : L ∈ sizes) (p : 0 < ρ) : dimensions h p 2 = 4*ρ := rfl

lemma full_width (w : Mesh 1) (ρ : ℝ) {j : Axis} (a : j ≠ 2) :
    shortShape ρ w j = w.sides j := by
  fin_cases j
  · exact Subtype.ext (max_eq_right (w.sides 0).pos)
  · exact Subtype.ext (max_eq_right (w.sides 1).pos)
  exact False.elim (a rfl)

def onAux (ρ : ℝ) (w : Mesh 1) (a : Chart.Index) :=
  pivot (shortShape ρ w) + LocalPhase.node _ a

lemma aux_space (ρ : ℝ) (w : Mesh 1) (x : Site w.sides) (d : ℕ) {j : Axis} (l : j ≠ 2) :
    (onAux ρ w (offsets d x) j).val = (x j).val := by
  simp only [onAux,Pi.add_apply,LocalPhase.node,pivot,offsets,if_neg l]
  rw [full_width w ρ l]
  simp only [ZMod.natCast_zmod_val,Pi.sub_apply,pivot,add_sub_cancel]

lemma aux_time (ρ : ℝ) (w : Mesh 1) (a : Chart.Index) (t : a 2 ≤ 2*blocks ρ w) :
    (onAux ρ w a 2).val = a 2 + 3 := by
  have e : (shortShape ρ w 2).val = 2*width (blocks ρ w) := paired_time ..
  have z : a 2+3 < (shortShape ρ w 2).val := by unfold width at *;omega
  simpa only [onAux,Pi.add_apply,LocalPhase.node,pivot,Nat.cast_add,Nat.cast_ofNat,add_comm]
    using ZMod.val_natCast_of_lt z

lemma reflected_val (x : Site N) : (reflectSite x 2).val + ((x 2).val+1) = (N 2).val := by
  have h := (x 2).val_lt
  have l : (N 2).val - ((x 2).val+1) < (N 2).val := by omega
  have t : reflectSite x 2 = ↑((N 2).val - ((x 2).val+1)) := by
    rw [time_read,Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_zmod_val];abel
  rw [t,ZMod.val_natCast_of_lt l]
  omega

lemma reflected_space (x : Site N) {j : Axis} (p : j ≠ 2) :
    reflectSite x j = x j := by simp [reflectSite,rev,Half.mirror,p]


end YMCS.Marked.XJ.Match
end

/-! ## Quarter -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


namespace Marks
variable (x : Marks w n)

def frontNode (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n) :=
  onAux ρ (w u) (x.positions X ρ u i)

lemma early_limit (p : 0 < ρ) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * ((x.frontNode X ρ u i 2).val:ℝ)) H (𝓝 ρ) := by
  have a := (x.tick_limit p t i).add (((spacing X.1).comp (x.thermal t)).mul_const 3)
  rw [zero_mul,add_zero] at a
  refine a.congr' ?_
  filter_upwards [x.time_valid p t] with u e
  simp only [frontNode,aux_time _ _ _ (e i).2,time_index,Nat.cast_add,Nat.cast_ofNat,
    Function.comp_apply]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (e i).1]
  ring

lemma late_limit (h : X.1 ∈ sizes) (p : 0 < ρ) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * ((reflectSite (x.frontNode X ρ u i) 2).val:ℝ)) H (𝓝 (3*ρ)) := by
  have a := (period_at (shorter h p (x.thermal t)) 2).sub
    ((x.early_limit p t i).add ((spacing X.1).comp (x.thermal t)))
  rw [shorter_time,show 4*ρ-(ρ+0)=3*ρ by ring] at a
  refine a.congr fun u => ?_
  have e := congrArg (Nat.cast : ℕ → ℝ) (reflected_val (x.frontNode X ρ u i))
  push_cast at e
  change (w u).a * ((shortShape ρ (w u) 2).val:ℝ) - (_ + (w u).a) = _
  rw [← e]
  ring

def twinMark (X : Samples n) (ρ : ℝ) (c : Bool) (u : α) (i : Fin n) :=
  if c then reflectSite (x.frontNode X ρ u i) else x.frontNode X ρ u i

def shortWind (u : α) (i : Fin n) (j : Axis) : ℤ := if j = 2 then 0 else x.wind u i j

def facePhase (X : Samples n) (c : Bool) (i : Fin n) (j : Axis) : ℝ :=
  if j = 2 then (if c then 3/4 else 1/4) else X.2 i j

lemma twin_limit (h : X.1 ∈ sizes) (p : 0 < ρ) (t : x.Approaches H X) (c : Bool)
    (i : Fin n) (j : Axis) :
    Tendsto (fun u => (((x.twinMark X ρ c u i j).val:ℝ) / (shortShape ρ (w u) j).val +
      x.shortWind u i j)) H (𝓝 (facePhase X c i j)) := by
  by_cases z : j = 2
  · subst j
    have a := period_at (shorter h p (x.thermal t)) 2
    rw [shorter_time] at a
    have b : 4*ρ ≠ 0 := by positivity
    cases c
    · have q := (x.early_limit p t i).div a b
      rw [show ρ/(4*ρ) = 1/4 by field_simp] at q
      refine q.congr fun u => ?_
      simp only [twinMark,shortWind,if_true,Bool.false_eq_true,if_false,Int.cast_zero,add_zero]
      exact mul_div_mul_left _ _ (w u).pos.ne'
    have q := (x.late_limit h p t i).div a b
    rw [show 3*ρ/(4*ρ) = 3/4 by field_simp] at q
    refine q.congr fun u => ?_
    simp only [twinMark,shortWind,if_true,Int.cast_zero,add_zero]
    exact mul_div_mul_left _ _ (w u).pos.ne'
  unfold facePhase
  rw [if_neg z]
  refine (x.sample_at t i j).congr fun u => ?_
  cases c <;> simp only [twinMark,frontNode,positions,if_true,Bool.false_eq_true,if_false,
    reflected_space _ z,aux_space _ _ _ _ z,shortWind,if_neg z,full_width _ _ z]

end Marks


end YMCS.Marked.XJ.Match
end

/-! ## Copies -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


/-- A cluster of distinct spatial locations. Only its spatial
coordinates will be used. -/
def SpatiallyDistinct (A : ι → Axis → ℝ) :=
  ∀ i j, i ≠ j → ∃ a, a ≠ 2 ∧ ∀ z : ℤ, A i a - A j a ≠ z

def positionsTwice (A : ι → Axis → ℝ) (b : Bool × ι) (a : Axis) : ℝ :=
  if a = 2 then (if b.1 then 3/4 else 1/4) else A b.2 a

def doubled {m : ℕ} (L : Period) (A : ι → Axis → ℝ) (e : Fin m ≃ Bool × ι) : Samples m :=
  (L,positionsTwice A ∘ e)

lemma opposite_face (b c : Bool) (f : b ≠ c) (z : ℤ) :
    (if b then (3:ℝ)/4 else 1/4) - (if c then (3:ℝ)/4 else 1/4) ≠ (z:ℝ) := by
  intro h
  have q : 2*z = 1 ∨ 2*z = -1 := by
    have y : 2*(z:ℝ) = 1 ∨ 2*(z:ℝ) = -1 := by
      cases b <;> cases c <;> simp_all <;> first | left;linarith | right;linarith
    exact_mod_cast y
  omega

lemma doubled_clear {A : ι → Axis → ℝ} (h : L ∈ sizes) (b : SpatiallyDistinct A)
    (e : Fin m ≃ Bool × ι) : doubled L A e ∈ separated m := by
  refine ⟨h,fun i j d => ?_⟩
  by_cases a : (e i).1 = (e j).1
  · obtain ⟨s,y,f⟩ := b (e i).2 (e j).2 (fun u => d (e.injective (Prod.ext a u)))
    exact ⟨s,by simpa only [doubled,Function.comp_apply,positionsTwice,if_neg y]⟩
  exact ⟨2,opposite_face _ _ a⟩

/-- Only identical label lists on two copies of the same limiting
spatial configuration at fractions 1/4 and 3/4. The two lattice
approximations are free to vary independently. -/
def ReplicaLimits (k : ℤ) : Prop :=
  ∀ (ι : Type) (m : ℕ) (e : Fin m ≃ Bool × ι) (A : ι → Axis → ℝ),
    SpatiallyDistinct A → ∀ L ∈ sizes, ∀ p : ι → Label,
      ∃ z, Tendsto (localRead k (fun j => p (e j).2))
        (approach fieldNode (doubled L A e)) (𝓝 z)

lemma replicas_required (a : SeparatedProducts k) : ReplicaLimits k := by
  intro ι m e A b L h p
  exact (high_iff _).mpr a _ _ _ (doubled_clear h b e)

def Slice (X : Samples n) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j ∈ S, phaseOf X i = phaseOf X j

def projection (X : Samples n) (S : Finset (Fin n)) : S → Axis → ℝ := fun j => X.2 j.val

lemma projected (h : X ∈ separated n) (q : Slice X S) : SpatiallyDistinct (projection X S) := by
  intro i j d
  obtain ⟨a,v⟩ := h.2 i.val j.val (fun u => d (Subtype.ext u))
  refine ⟨a,?_,v⟩
  intro y
  subst a
  have g := q _ i.property _ j.property
  apply v (⌊X.2 i.val 2⌋ - ⌊X.2 j.val 2⌋)
  rw [Int.cast_sub]
  unfold phaseOf Int.fract at g
  linarith


end YMCS.Marked.XJ.Match
end

/-! ## Joined -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y : Marks w n}

def chooseMarks (x y : Marks w n) (c : Bool) := if c then y else x

def joined (x y : Marks w n) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) (u : α) : Observation 1 m where
  grid := auxiliary h p (w u)
  node i := (chooseMarks x y (e i).1).twinMark X ρ (e i).1 u (e i).2.val
  turns i := (chooseMarks x y (e i).1).shortWind u (e i).2.val

theorem joined_limit (h : X.1 ∈ sizes) (p : 0 < ρ) (e : Fin m ≃ Bool × S)
    (a : x.Approaches H X) (b : y.Approaches H X) :
    Tendsto (joined x y h p e) H
      (approach fieldNode (doubled (dimensions h p) (projection X S) e)) := by
  have z := tendsto_comap_iff.mp (shorter h p (x.thermal a))
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  have t : (chooseMarks x y (e i).1).Approaches H X := by
    unfold chooseMarks;split <;> assumption
  exact (chooseMarks x y (e i).1).twin_limit h p t _ (e i).2.val j

def piece (k : ℤ) (w : Mesh 1) (S : Finset (Fin n)) (P : Fin n → Label)
    (z : Fin n → Site w.sides) (U : Field w.sides) :=
  ∏ i ∈ S, localQ w.a (beta 1 w.a) k (P i) (z i) U

def sliceValue (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (x : Marks w n) (c : Bool) (u : α) :=
  piece k (auxiliary h p (w u)) S P (x.twinMark X ρ c u)

def crossValue (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) :=
  pairRead (beta 1 (w u).a) k (sliceValue k h p P S x false u) (sliceValue k h p P S y true u)

theorem cross_eq (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (x y : Marks w n) (e : Fin m ≃ Bool × S) (u : α) :
    localRead k (fun j => P (e j).2.val) (joined x y h p e u) =
      crossValue k h p P S x y u := by
  let o := auxiliary h p (w u)
  apply congrArg (expectation (N:=o.sides) (beta 1 o.a) k)
  funext U
  let g := fun j : Bool × S => localQ o.a (beta 1 o.a) k (P j.2.val)
    ((chooseMarks x y j.1).twinMark X ρ j.1 u j.2.val) U
  change ∏ i, g (e i) = _
  rw [Equiv.prod_comp e g,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  unfold g
  simp only [chooseMarks,Bool.false_eq_true,if_true,if_false]
  unfold sliceValue piece
  exact congrArg₂ (· * ·)
    (prod_attach S (fun i => localQ o.a (beta 1 o.a) k (P i) (x.twinMark X ρ false u i) U))
    (prod_attach S (fun i => localQ o.a (beta 1 o.a) k (P i) (y.twinMark X ρ true u i) U))


end YMCS.Marked.XJ.Match
end

/-! ## Gram -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


lemma local_mirror (k : ℤ) (a β : ℝ) (x : Site N) (p : Label) (U : Field N) :
    conj (localQ a β k p x (reflectField U)) =
      parity 2 p * localQ a β k p (reflectSite x) U := by
  have h := ((yTensor N β p).centered β k).mirror x U
  simp only [Tensor.centered,yTensor,center] at h
  rw [localQ,map_div₀,map_pow,Complex.conj_ofReal,localQ,target,target,h,mul_div_assoc]

lemma slice_cont (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (S : Finset (Fin n))
    (P : Fin n → Label) (x : Marks w n) (c : Bool) (u : α) :
    Continuous (sliceValue k h p P S x c u) := by
  unfold sliceValue piece
  exact continuous_finsetProd _ fun _ _ =>
    ((Y_continuous ..).sub continuous_const).div_const _

def gram (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) :=
  innerRP (beta 1 (w u).a) k (sliceValue k h p P S x false u) (sliceValue k h p P S y false u)

lemma gram_formula (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) :
    gram k h p P S x y u = (∏ i ∈ S, parity 2 (P i)) * crossValue k h p P S x y u := by
  unfold gram innerRP crossValue pairRead sliceValue piece
  simp only [Marks.twinMark,if_true,Bool.false_eq_true,if_false,map_prod,local_mirror,
    prod_mul_distrib,mul_left_comm _ (∏ i ∈ S, parity 2 (P i)),expect_factor]
  rfl

theorem common_gram (a : ReplicaLimits k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (s : Slice X S) (w : α → Mesh 1) (H : Filter α) :
    ∃ z : ℂ, ∀ x y : Marks w n, x.Approaches H X → y.Approaches H X →
      Tendsto (gram k h.1 p P S x y) H (𝓝 z) := by
  let e := (Fintype.equivFin (Bool × S)).symm
  obtain ⟨z,t⟩ := a _ _ e _ (projected h s) _ (shorter_pos h.1 p) (fun i => P i.val)
  refine ⟨(∏ i ∈ S, parity 2 (P i))*z,fun x y l v => ?_⟩
  refine ((t.comp (joined_limit h.1 p e l v)).const_mul _).congr fun u => ?_
  exact (congrArg (_ * ·) (cross_eq k h.1 p P x y e u)).trans (gram_formula ..).symm


end YMCS.Marked.XJ.Match
end

/-! ## GramNorm -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def rpDistance (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  normRP β k (fun U => F U - G U)

lemma four_grams (β : ℝ) (k : ℤ) (f : Continuous F) (g : Continuous G) :
    rpDistance β k F G = Real.sqrt
      ((innerRP β k F F - innerRP β k F G) - (innerRP β k G F - innerRP β k G G)).re := by
  have c : Continuous (fun U => F U - G U) := f.sub g
  unfold rpDistance normRP
  rw [inner_sub_left β k f g c,inner_sub_right β k f g f,inner_sub_right β k f g g]

variable {x y : Marks w n}

lemma gram_consequences (a : ReplicaLimits k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (s : Slice X S) (l : x.Approaches H X) (v : y.Approaches H X) :
    (∃ z : ℝ, Tendsto (fun u => normRP (beta 1 (w u).a) k
      (sliceValue k h.1 p P S x false u)) H (𝓝 z)) ∧
    Tendsto (fun u => rpDistance (beta 1 (w u).a) k (sliceValue k h.1 p P S x false u)
      (sliceValue k h.1 p P S y false u)) H (𝓝 0) := by
  obtain ⟨z,o⟩ := common_gram a h p P s w H
  have t : Continuous (fun c : ℂ => Real.sqrt c.re) :=
    Real.continuous_sqrt.comp Complex.continuous_re
  refine ⟨⟨_,(t.tendsto z).comp (o _ _ l l)⟩,?_⟩
  have g := (t.tendsto _).comp
    (((o _ _ l l).sub (o _ _ l v)).sub ((o _ _ v l).sub (o _ _ v v)))
  simp only [sub_self,Complex.zero_re,Real.sqrt_zero] at g
  exact g.congr fun u => (four_grams _ _ (slice_cont ..) (slice_cont ..)).symm


end YMCS.Marked.XJ.Match
end

/-! ## Occupied -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


structure Occupied (r : ℕ) (N : Shape) (z : ℕ) (F : Input → ℂ) : Prop where
  support : Supported r F
  meas : Measurable F
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ U, ‖F U‖ ≤ M
  cont : Continuous (fun U : Field N => F (Unpaired.later z (input U)))

variable {z : ℕ} {F G : Input → ℂ}

lemma Occupied.sub (h : Occupied r N z F) (g : Occupied r N z G) :
    Occupied r N z (fun U => F U - G U) := by
  refine ⟨fun U V t => by rw [h.support U V t,g.support U V t],
    h.meas.sub g.meas,?_,h.cont.sub g.cont⟩
  obtain ⟨M,p,b⟩ := h.bounded
  obtain ⟨P,l,a⟩ := g.bounded
  exact ⟨M+P,by positivity,fun U => (norm_sub_le _ _).trans (add_le_add (b _) (a _))⟩

lemma occupied_prod {F : ι → Input → ℂ} {T : Finset ι} (h : ∀ i ∈ T, Occupied r N z (F i)) :
    Occupied r N z (fun U => ∏ i ∈ T, F i U) := by
  refine ⟨fun U V t => prod_congr rfl (fun i a => (h i a).support U V t),
    Finset.measurable_prod _ (fun i a => (h i a).meas),?_,
    continuous_finsetProd _ (fun i a => (h i a).cont)⟩
  have g (i : ι) : ∃ M : ℝ, 0 < M ∧ ∀ U, i ∈ T → ‖F i U‖ ≤ M := by
    by_cases p : i ∈ T
    · obtain ⟨M,v,u⟩ := (h i p).bounded
      exact ⟨M,v,fun U _ => u U⟩
    exact ⟨1,zero_lt_one,fun _ a => False.elim (p a)⟩
  choose M m b using g
  refine ⟨∏ i ∈ T, M i,prod_pos (fun i _ => m i),fun U => ?_⟩
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i a => b i U a)

def blankSpace (ρ : ℝ) (w : Mesh 1) := lengthT w - 2*blocks ρ w

def fittedWord (k : ℤ) (w : Mesh 1) (T : Finset ℝ) (J : ℝ → Input → ℂ) :=
  expectation (beta 1 w.a) k (pullTest w.sides (stringTest T (landing w) J))

def legNorm (k : ℤ) (ρ : ℝ) (w : Mesh 1) (F : Input → ℂ) :=
  normRP (beta 1 w.a) k (pullTest (shortShape ρ w) F)

def Legal (ρ : ℝ) (w : Mesh 1) (s : ℝ) (F : Input → ℂ) :=
  Occupied (2*blocks ρ w+8) w.sides (landing w s) F


end YMCS.Marked.XJ.Match
end

/-! ## WordControl -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


theorem legal_estimate (k : ℤ) {N : Shape} {t a b s d : ℕ} {T : Finset ℝ}
    {F : ℝ → Input → ℂ} {z : ℝ → ℕ}
    (u : 0 ≤ β) (q : dim t a b = N) (r : 0 < d) (m : 0 < s) (v : t = s + 2*d)
    (p : Ordered T z (fun _ => width d) s)
    (l : ∀ j ∈ T, Occupied (2*d+8) N (z j) (F j)) :
    ‖expectation β k (pullTest N (stringTest T z F))‖^2 ≤
      (∏ j ∈ T, normRP β k (pullTest (paired d a b) (F j))^2 *
        Real.exp (penalty β k t (2*width d) a b)) *
        Real.exp (2*penalty β k t (2*d) a b) := by
  subst N
  exact complex_string (w:=fun _ => 2*d+8) (F:=F) u k a b
    (fun j h => ⟨(l j h).support,(l j h).meas,(l j h).bounded⟩) m (by omega) v p

theorem group_control (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (o : (phases X).Nonempty) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ w : Mesh 1 in approach thermalNode X.1,
      ∀ F : ℝ → Input → ℂ, (∀ j ∈ phases X, Legal ρ w j (F j)) →
      ‖fittedWord k w (phases X) F‖^2 ≤ (∏ j ∈ phases X, legNorm k ρ w (F j)^2 * P) * Q := by
  obtain ⟨P,Q,a,b,m⟩ := pressure_bounds k h p
  refine ⟨P,Q,a,b,?_⟩
  filter_upwards [m,fits_limit (w:=id) p s tendsto_id] with w c y F f
  change Fits X ρ w at y
  obtain ⟨j,t⟩ := o
  have z := y.1 j t
  have u : 0 < lengthT w - 2*blocks ρ w := by omega
  have g := legal_estimate k (beta_pos w).le (identity_dim w.sides) (blocks_pos ρ w) u
    (show lengthT w = lengthT w - 2*blocks ρ w + 2*blocks ρ w by omega) y f
  exact g.trans (mul_le_mul
    (prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun _ _ => mul_le_mul_of_nonneg_left c.1 (sq_nonneg _))) c.2
      (Real.exp_pos _).le (prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) a))

lemma limit_of_squares {f : α → ℂ} {g : α → ℝ} (b : ∀ᶠ u in H, ‖f u‖^2 ≤ g u)
    (t : Tendsto g H (𝓝 0)) : Tendsto f H (𝓝 0) := by
  have a := (Real.continuous_sqrt.tendsto _).comp t
  rw [Real.sqrt_zero] at a
  exact squeeze_zero_norm' (b.mono fun _ e => Real.le_sqrt_of_sq_le e) a


end YMCS.Marked.XJ.Match
end

/-! ## SmallLeg -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {J : α → ℝ → Input → ℂ}

theorem group_zero (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (t : Tendsto w H (approach thermalNode X.1))
    (g : ∀ᶠ u in H, ∀ j ∈ phases X, Legal ρ (w u) j (J u j))
    (z : ℝ → ℝ)
    (f : ∀ j ∈ phases X, Tendsto (fun u => legNorm k ρ (w u) (J u j)) H (𝓝 (z j)))
    (o : ∃ j ∈ phases X, z j = 0) :
    Tendsto (fun u => fittedWord k (w u) (phases X) (J u)) H (𝓝 0) := by
  obtain ⟨j,v,r⟩ := o
  obtain ⟨P,Q,_,_,m⟩ := group_control k h p s ⟨j,v⟩
  have b : Tendsto (fun u => (∏ i ∈ phases X, legNorm k ρ (w u) (J u i)^2 * P)*Q) H
      (𝓝 ((∏ i ∈ phases X, z i^2*P)*Q)) :=
    (tendsto_finsetProd _ (fun i a => ((f i a).pow 2).mul_const P)).mul_const Q
  rw [prod_eq_zero v (by simp [r]),zero_mul] at b
  refine limit_of_squares ?_ b
  filter_upwards [t.eventually m,g] with u a e
  exact a _ e

def differenceWord (F G : ℝ → Input → ℂ) (j : ℝ) :=
  Function.update G j (fun U => F j U - G j U)

lemma word_step (k : ℤ) (ρ : ℝ) (o : Mesh 1) (T : Finset ℝ) {j : ℝ} (h : j ∈ T)
    (F G : ℝ → Input → ℂ) (a : ∀ t ∈ T, Legal ρ o t (F t)) (b : ∀ t ∈ T, Legal ρ o t (G t))
    (f : ∀ i ∈ T, i ≠ j → F i = G i) :
    fittedWord k o T F - fittedWord k o T G = fittedWord k o T (differenceWord F G j) := by
  have c : Continuous (pullTest o.sides (stringTest T (landing o) F)) :=
    continuous_finsetProd _ (fun i e => (a i e).cont)
  have d : Continuous (pullTest o.sides (stringTest T (landing o) G)) :=
    continuous_finsetProd _ (fun i e => (b i e).cont)
  rw [fittedWord,fittedWord,fittedWord,lin_sub _ _ c d]
  apply congrArg (expectation _ _)
  funext U
  unfold pullTest stringTest
  apply replace_prod h
  · simp only [differenceWord,Function.update_self]
  intro i l m
  simp only [differenceWord,Function.update_of_ne m,f i l m,and_self]


end YMCS.Marked.XJ.Match
end

/-! ## Hybrid -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def Ready (H : Filter α) (k : ℤ) (ρ : ℝ) (w : α → Mesh 1) (T : Finset ℝ)
    (F : ℝ → α → Input → ℂ) :=
  ∀ i ∈ T, (∀ᶠ u in H, Legal ρ (w u) i (F i u)) ∧
    ∃ z, Tendsto (fun u => legNorm k ρ (w u) (F i u)) H (𝓝 z)

def evalGroup (k : ℤ) (w : α → Mesh 1) (T : Finset ℝ) (F : ℝ → α → Input → ℂ) (u : α) :=
  fittedWord k (w u) T (fun i => F i u)

def Nearby (H : Filter α) (k : ℤ) (ρ : ℝ) (w : α → Mesh 1) (j : ℝ)
    (F G : ℝ → α → Input → ℂ) :=
  Tendsto (fun u => legNorm k ρ (w u) (fun V => F j u V - G j u V)) H (𝓝 0)

variable {A B : ℝ → α → Input → ℂ}

theorem hybrid_step (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (t : Tendsto w H (approach thermalNode X.1)) {j : ℝ} (r : j ∈ phases X)
    (a : Ready H k ρ w (phases X) A) (b : Ready H k ρ w (phases X) B)
    (f : ∀ i ∈ phases X, i ≠ j → A i = B i)
    (g : Nearby H k ρ w j A B) :
    Tendsto (fun u => evalGroup k w (phases X) A u - evalGroup k w (phases X) B u) H (𝓝 0) := by
  let J := fun u => differenceWord (fun i => A i u) (fun i => B i u) j
  have la : ∀ᶠ u in H, ∀ i ∈ phases X, Legal ρ (w u) i (A i u) := by
    rw [eventually_all_finset]
    exact fun i e => (a i e).1
  have lb : ∀ᶠ u in H, ∀ i ∈ phases X, Legal ρ (w u) i (B i u) := by
    rw [eventually_all_finset]
    exact fun i e => (b i e).1
  have l : ∀ᶠ u in H, ∀ i ∈ phases X, Legal ρ (w u) i (J u i) := by
    filter_upwards [la,lb] with u x y i v
    by_cases m : i = j
    · subst i
      simp only [J,differenceWord,Function.update_self]
      exact Occupied.sub (x j v) (y j v)
    simp only [J,differenceWord,Function.update_of_ne m]
    exact y i v
  have q (i : ℝ) : ∃ v : ℝ, (i = j → v = 0) ∧
      (i ∈ phases X → Tendsto (fun u => legNorm k ρ (w u) (J u i)) H (𝓝 v)) := by
    by_cases m : i = j
    · subst i
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp only [J,differenceWord,Function.update_self]
      exact g
    by_cases y : i ∈ phases X
    · obtain ⟨v,t⟩ := (b i y).2
      refine ⟨v,fun u => False.elim (m u),fun _ => ?_⟩
      simp only [J,differenceWord,Function.update_of_ne m]
      exact t
    exact ⟨0,fun _ => rfl,fun u => False.elim (y u)⟩
  choose v c d using q
  refine (group_zero k h p s t l v d ⟨j,r,c j rfl⟩).congr' ?_
  filter_upwards [la,lb] with u x y
  exact (word_step k ρ (w u) _ r _ _ x y (fun i v m => congrFun (f i v m) u)).symm


end YMCS.Marked.XJ.Match
end

/-! ## Stability -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {A B : ℝ → α → Input → ℂ}

theorem all_groups (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (t : Tendsto w H (approach thermalNode X.1))
    (a : Ready H k ρ w (phases X) A) (b : Ready H k ρ w (phases X) B)
    (g : ∀ j ∈ phases X, Nearby H k ρ w j A B) :
    Tendsto (fun u => evalGroup k w (phases X) A u - evalGroup k w (phases X) B u) H (𝓝 0) := by
  let M (U : Finset ℝ) (i : ℝ) := if i ∈ U then A i else B i
  have m (U : Finset ℝ) : Ready H k ρ w (phases X) (M U) := by
    intro j v
    by_cases l : j ∈ U
    · simpa only [M,if_pos l] using a j v
    simpa only [M,if_neg l] using b j v
  let W := evalGroup k w (phases X)
  have f (U : Finset ℝ) (v : U ⊆ phases X) :
      Tendsto (fun u => W (M U) u - W B u) H (𝓝 0) := by
    induction U using Finset.induction_on with
    | empty =>
      have z : M ∅ = B := by funext i;simp [M]
      simp only [z,sub_self];exact tendsto_const_nhds
    | @insert j U e ih =>
      obtain ⟨l,q⟩ := insert_subset_iff.mp v
      have d := hybrid_step k h p s t l (m (insert j U)) (m U)
        (by intro i _ z; simp [M,z]) (by simpa only [Nearby,M,mem_insert_self,if_true,if_neg e] using g j l)
      simpa only [sub_add_sub_cancel,zero_add,W] using d.add (ih q)
  refine (f _ Subset.rfl).congr fun u => ?_
  apply congrArg (· - W B u)
  apply congrArg (expectation _ _)
  funext V
  unfold pullTest stringTest
  apply prod_congr rfl
  intro i l
  simp only [M,if_pos l]



def cluster (X : Samples n) (S : Finset (Fin n)) (t : ℝ) :=
  S.filter fun i => phaseOf X i = t

lemma by_time (X : Samples n) (S : Finset (Fin n)) (t : ℝ) :
    Slice X (cluster X S t) :=
  fun _ a _ b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm

def clusterPort (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label) (S : Finset (Fin n))
    (x : Marks w n) (t : ℝ) (u : α) (V : Input) :=
  ∏ i ∈ cluster X S t, (LeafTest.curvature (w u).a (beta 1 (w u).a) (P i)).port
    (beta 1 (w u).a) k (shortShape ρ (w u)) (x.positions X ρ u i) V


end YMCS.Marked.XJ.Match
end

/-! ## ControlRule -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


/-- A local alternative to the existence of all the two-copy limits.
These are only bounds and within-mesh continuity estimates for positive
readings on the auxiliary boxes. No cross-mesh comparisons here. -/
def SliceControl (k : ℤ) : Prop :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) {ρ : ℝ} (p : 0 < ρ)
    (P : Fin n → Label) {S : Finset (Fin n)}, Slice X S →
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x y : Marks w n},
    x.Approaches H X → y.Approaches H X →
    (∃ M : ℝ, ∀ᶠ u in H, normRP (beta 1 (w u).a) k
      (sliceValue k h.1 p P S x false u) ≤ M) ∧
    Tendsto (fun u => rpDistance (beta 1 (w u).a) k (sliceValue k h.1 p P S x false u)
      (sliceValue k h.1 p P S y false u)) H (𝓝 0)

lemma control_required (a : ReplicaLimits k) : SliceControl k := by
  intro n X h ρ p P S s α H w x y t l
  obtain ⟨⟨z,g⟩,f⟩ := gram_consequences a h p P s t l
  exact ⟨⟨z+1,(g.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ u => u.le)⟩,f⟩

lemma sublimit {f : α → ℝ} (U : Ultrafilter α) (h : ∀ u, 0 ≤ f u)
    (g : ∃ M : ℝ, ∀ᶠ u in (U : Filter α), f u ≤ M) :
    ∃ z, Tendsto f (U : Filter α) (𝓝 z) := by
  obtain ⟨M,t⟩ := g
  have v : (Ultrafilter.map f U : Filter ℝ) ≤ 𝓟 (Set.Icc 0 M) :=
    le_principal_iff.mpr (show ∀ᶠ u in (U : Filter α), f u ∈ Set.Icc 0 M from
      t.mono fun u z => ⟨h u,z⟩)
  obtain ⟨z,_,a⟩ := isCompact_Icc.ultrafilter_le_nhds _ v
  exact ⟨z,a⟩


end YMCS.Marked.XJ.Match
end

/-! ## Cluster -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y : Marks w n}

lemma port_valid (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) (j : ℝ) :
    ∀ᶠ u in H, Legal ρ (w u) j (clusterPort k X ρ P S x j u) := by
  have q := x.thermal t
  filter_upwards [q.eventually (wide_eventually h),
    (shorter h p q).eventually (wide_eventually (shorter_pos h p)),x.time_valid p t]
    with u a b v
  change Wide (shortShape ρ (w u)) at b
  let J := fun i => LeafTest.curvature (w u).a (beta 1 (w u).a) (P i)
  apply occupied_prod (F:=fun i => (J i).port (beta 1 (w u).a) k
    (shortShape ρ (w u)) (x.positions X ρ u i))
  intro i _
  have z := (v i).2
  refine ⟨(J i).port_local b _ _ (by omega),(J i).port_meas ..,(J i).port_bound ..,?_⟩
  simp only [LeafTest.port_field _ b a]
  exact ((J i).cont _).sub continuous_const

lemma port_on_short (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (j : ℝ) (u : α) :
    pullTest (shortShape ρ (w u)) (clusterPort k X ρ P S x j u) =
      sliceValue k h p P (cluster X S j) x false u := by
  funext U
  unfold pullTest clusterPort sliceValue piece
  apply prod_congr rfl
  intro i _
  have c := congrFun ((LeafTest.curvature (w u).a (beta 1 (w u).a) (P i)).port_pull
    (beta 1 (w u).a) k (shortShape ρ (w u)) (x.positions X ρ u i)) U
  rw [LeafTest.curvature_eq] at c
  exact c

theorem port_ready {H : Ultrafilter α} (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    Ready H k ρ w (phases X) (clusterPort k X ρ P S x) := by
  intro i _
  refine ⟨port_valid k h.1 p P S t i,?_⟩
  obtain ⟨z,f⟩ := sublimit H (fun _ => Real.sqrt_nonneg _) (a h p P (by_time X S i) t t).1
  refine ⟨z,f.congr fun u => ?_⟩
  rw [legNorm,port_on_short k h.1 p]
  rfl

theorem port_near (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (l : y.Approaches H X)
    (j : ℝ) :
    Nearby H k ρ w j (clusterPort k X ρ P S x) (clusterPort k X ρ P S y) := by
  refine (a h p P (by_time X S j) t l).2.congr fun u => ?_
  rw [rpDistance,← port_on_short k h.1 p P S x j u,← port_on_short k h.1 p P S y j u]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## UnfoldWord -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y : Marks w n}

def localList (o : Mesh 1) (P : Fin n → Label) :=
  fun i => LeafTest.curvature o.a (beta 1 o.a) (P i)

def borrowed (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (S : Finset (Fin n)) (x : Marks w n) (u : α) :=
  basedWord (beta 1 (w u).a) k (shortShape ρ (w u)) S (x.loc u) (localList (w u) P)

lemma long_eq (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, evalGroup k w (phases X) (clusterPort k X ρ P S x) u = borrowed k ρ P S x u := by
  have q := x.thermal t
  filter_upwards [q.eventually (wide_eventually h),
    (shorter h p q).eventually (wide_eventually (shorter_pos h p)),x.time_valid p t]
    with u a b v
  change Wide (shortShape ρ (w u)) at b
  let shift := clockStep (w u).sides ((blocks ρ (w u):ℤ)+4)
  rw [borrowed,based_move _ _ _ _ _ _ shift]
  unfold evalGroup fittedWord basedWord moment
  apply congrArg (expectation _ _)
  funext U
  unfold pullTest stringTest clusterPort
  have z : ∀ i ∈ S, phaseOf X i ∈ phases X := fun i _ => contains_phase _ _
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to z
    (fun i => (localList (w u) P i).based (beta 1 (w u).a) k (shortShape ρ (w u))
      (x.loc u i + shift) U))
  apply prod_congr rfl
  intro j _
  unfold cluster
  apply prod_congr rfl
  intro i e
  obtain ⟨_,rfl⟩ := mem_filter.mp e
  rw [LeafTest.port_field _ b a,x.address_eq X ρ u i (v i).1]
  rfl

theorem borrowed_near {H : Ultrafilter α} (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => borrowed k ρ P S x u - borrowed k ρ P S y u) H (𝓝 0) := by
  have g := all_groups k h.1 p s (x.thermal t) (port_ready (H:=H) a h p P S t)
    (port_ready (H:=H) a h p P S l) (fun i _ => port_near a h p P S t l i)
  refine g.congr' ?_
  filter_upwards [long_eq k h.1 p P S t,long_eq k h.1 p P S l] with u b c
  exact congrArg₂ (· - ·) b c


end YMCS.Marked.XJ.Match
end

/-! ## BoundShift -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def Capped (H : Filter α) (F : α → ℂ) := ∃ M : ℝ, ∀ᶠ u in H, ‖F u‖ ≤ M

lemma group_cap (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (t : Tendsto w H (approach thermalNode X.1)) (o : (phases X).Nonempty)
    {A : ℝ → α → Input → ℂ} (a : Ready H k ρ w (phases X) A) :
    Capped H (evalGroup k w (phases X) A) := by
  obtain ⟨P,Q,_,_,m⟩ := group_control k h p s o
  have l : ∀ᶠ u in H, ∀ i ∈ phases X, Legal ρ (w u) i (A i u) := by
    rw [eventually_all_finset]
    exact fun i e => (a i e).1
  choose! z g using fun i e => (a i e).2
  have b : Tendsto (fun u => (∏ i ∈ phases X, legNorm k ρ (w u) (A i u)^2 * P)*Q) H
      (𝓝 ((∏ i ∈ phases X, z i^2*P)*Q)) :=
    (tendsto_finsetProd _ (fun i j => ((g i j).pow 2).mul_const P)).mul_const Q
  refine ⟨Real.sqrt ((∏ i ∈ phases X, z i^2*P)*Q+1),?_⟩
  filter_upwards [l,t.eventually m,b.eventually (gt_mem_nhds (lt_add_one _))] with u x v f
  exact Real.le_sqrt_of_sq_le ((v (fun i => A i u) x).trans f.le)

lemma Capped.prod {A : ι → α → ℂ} (S : Finset ι) (a : ∀ i, Capped H (A i)) :
    Capped H (fun u => ∏ i ∈ S, A i u) := by
  choose C g using show ∀ i, ∃ M : ℝ, ∀ᶠ u in H, ‖A i u‖ ≤ M from a
  have z : ∀ᶠ u in H, ∀ i ∈ S, ‖A i u‖ ≤ C i := by
    rw [eventually_all_finset]
    exact fun i _ => g i
  refine ⟨∏ i ∈ S, C i,?_⟩
  filter_upwards [z] with u y
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) y

lemma Capped.small {A B : α → ℂ} (a : Capped H A) (b : Tendsto B H (𝓝 0)) :
    Tendsto (fun u => A u * B u) H (𝓝 0) := by
  obtain ⟨M,g⟩ := a
  have l := b.norm.const_mul M
  rw [norm_zero,mul_zero] at l
  refine squeeze_zero_norm' ?_ l
  filter_upwards [g] with u y
  rw [norm_mul];exact mul_le_mul_of_nonneg_right y (norm_nonneg _)


end YMCS.Marked.XJ.Match
end

/-! ## Actual -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y : Marks w n}

def renormShift (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (i : Fin n) (w : Mesh 1) :=
  -expectation (beta 1 w.a) k ((localList w P i).based (beta 1 w.a) k
    (shortShape ρ w) (pivot w.sides))

lemma mean_correction (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (i : Fin n) (o : Mesh 1)
    (y : Site o.sides) :
    -expectation (beta 1 o.a) k
      ((localList o P i).based (beta 1 o.a) k (shortShape ρ o) y) =
      renormShift k ρ P i o := by
  let J := localList o P i
  unfold renormShift LeafTest.based
  rw [← lin_sub _ _ (J.cont y) continuous_const,← lin_sub _ _ (J.cont (pivot o.sides)) continuous_const]
  rw [LeafTest.mean_uniform (localList o P i) _ _ y (pivot o.sides)]

lemma renorm_cap {H : Ultrafilter α} (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X) :
    Capped H (fun u => renormShift k ρ P i (w u)) := by
  obtain ⟨M,m⟩ := group_cap k h.1 p s (x.thermal t) ⟨_,contains_phase X i⟩
    (port_ready (H:=H) a h p P {i} t)
  refine ⟨M,?_⟩
  filter_upwards [m,long_eq k h.1 p P {i} t] with u c e
  rw [e] at c
  rw [← mean_correction _ _ _ _ _ (x.loc u i),norm_neg]
  simpa only [borrowed,basedWord,moment,prod_singleton] using c

theorem exact_recenter (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (x : Marks w n) (u : α) :
    localRead k P (x.obs u) =
    ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) *
      borrowed k ρ P T x u := by
  let J := localList (w u) P
  let β := beta 1 (w u).a
  let F := fun i => (J i).based β k (shortShape ρ (w u)) (x.loc u i)
  have z := expand_moment β k univ (F:=F)
    (fun i => ((J i).cont _).sub continuous_const)
  unfold F J β at z
  simp only [shifts,mean_correction] at z
  simp only [base_invariance _ (beta_pos (w u)).le,localList,LeafTest.curvature_eq] at z
  have d : (fun i j : Fin n => Classical.propDecidable (i = j)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [d] at z
  exact z


end YMCS.Marked.XJ.Match
end

/-! ## SameGrid -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


/-- If the duplicate tests satisfy bounds and continuity, all separated moments are stable
under simultaneous changes of all location approximations on the same
mesh. No separation of the limiting times is required. -/
theorem same_grid (a : SliceControl k) (h : X ∈ separated n)
    (P : Fin n → Label) {x y : Marks w n} (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => localRead k P (x.obs u) - localRead k P (y.obs u)) H (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U u
  have tx : x.Approaches (U : Filter α) X := Tendsto.mono_left t u
  have ly : y.Approaches (U : Filter α) X := Tendsto.mono_left l u
  obtain ⟨ρ,p,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  let D (T : Finset (Fin n)) (u : α) :=
    (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) *
      (borrowed k ρ P T x u - borrowed k ρ P T y u)
  have b (T : Finset (Fin n)) : Tendsto (D T) (U : Filter α) (𝓝 0) :=
    (Capped.prod (A:=fun i u => renormShift k ρ P i (w u))
      (univ \ T) (fun i => renorm_cap (H:=U) a h p s P i tx)).small (borrowed_near (H:=U) a h p s P T tx ly)
  have m := tendsto_finsetSum ((univ : Finset (Fin n)).powerset) (fun i _ => b i)
  simp only [sum_const_zero] at m
  refine m.congr fun u => ?_
  rw [exact_recenter k ρ P x,exact_recenter k ρ P y,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => mul_sub _ _ _)


end YMCS.Marked.XJ.Match
end

/-! ## RoundOnce -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def snap (q : ℕ+) (r : ℝ) : ZMod q.val := ↑⌊Int.fract r * q.val⌋₊

lemma snap_error (q : ℕ+) (r : ℝ) :
    |((snap q r).val:ℝ) / q.val + ⌊r⌋ - r| ≤ 1/(q.val:ℝ) := by
  have p : (0:ℝ) < q.val := Nat.cast_pos.mpr q.pos
  have c := Nat.floor_le (mul_nonneg (Int.fract_nonneg r) p.le)
  have b : ⌊Int.fract r * q.val⌋₊ < q.val := by
    exact_mod_cast c.trans_lt (mul_lt_of_lt_one_left p (Int.fract_lt_one _))
  rw [snap,ZMod.val_natCast_of_lt b]
  have t := Nat.lt_floor_add_one (Int.fract r * q.val)
  have z : (↑⌊Int.fract r * q.val⌋₊:ℝ)/q.val ≤ Int.fract r := (div_le_iff₀ p).mpr c
  rw [abs_le]
  constructor
  · have e : Int.fract r < ((⌊Int.fract r * q.val⌋₊:ℝ)+1)/q.val := (lt_div_iff₀ p).mpr t
    rw [add_div] at e
    unfold Int.fract at e ⊢
    linarith
  unfold Int.fract at z ⊢
  linarith [show (0:ℝ) ≤ 1/(q.val:ℝ) by positivity]

def rounded (w : Mesh 1) (A : Locations n) : Observation 1 n :=
  ⟨w,fun i j => snap (w.sides j) (A i j),fun i j => ⌊A i j⌋⟩

lemma reciprocal_limit (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (j : Axis) :
    Tendsto (fun u => 1 / (((w u).sides j).val:ℝ)) H (𝓝 0) := by
  have g := ((spacing L).comp v).div (period_at v j) (h j).ne'
  rw [zero_div] at g
  exact g.congr fun u => by
    simp only [Pi.div_apply,Function.comp_apply]
    field_simp
    exact div_self (w u).pos.ne'

lemma round_limit (h : X.1 ∈ sizes) (v : Tendsto w H (approach thermalNode X.1))
    {A : α → Locations n} (l : Tendsto A H (𝓝 X.2)) :
    Tendsto (fun u => rounded (w u) (A u)) H (approach fieldNode X) := by
  have a := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds (a.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  have t := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l i) j
  have y : Tendsto (fun u => (sample (rounded (w u) (A u))).2 i j - A u i j) H (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) (reciprocal_limit h v j)
    rw [Real.norm_eq_abs]
    exact snap_error _ _
  simpa only [sub_add_cancel,zero_add,Torus.sample] using y.add t


end YMCS.Marked.XJ.Match
end

/-! ## Completion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


/-- A density-to-convergence lemma. Both the approximation and
the point it approximates can move while testing continuity. -/
lemma complete_limit {Y : Type} [TopologicalSpace Y] {y : Y} [H.NeBot]
    {G : Y → α → ℂ} {F : α → ℂ}
    (s : Tendsto (fun v : Y × α => F v.2 - G v.1 v.2) ((𝓝 y) ×ˢ H) (𝓝 0))
    (d : ∃ᶠ v in 𝓝 y, ∃ z : ℂ, Tendsto (G v) H (𝓝 z)) :
    ∃ z, Tendsto F H (𝓝 z) := by
  apply (cauchy_iff_exists_le_nhds (l:=map F H)).mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε e => ?_⟩
  have g : 0 < ε/4 := by positivity
  obtain ⟨a,h,b,t,f⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp s _ g)
  obtain ⟨v,⟨z,l⟩,u⟩ := (d.and_eventually h).exists
  refine ⟨Metric.ball z (ε/2),?_,fun x i y j => ?_⟩
  · change ∀ᶠ i in H, dist (F i) z < ε/2
    filter_upwards [t,Metric.tendsto_nhds.mp l _ g] with i k m
    have r := f u k
    simp only [dist_zero_right,← dist_eq_norm] at r
    linarith only [dist_triangle (F i) (G v i) z,r,m]
  rw [Metric.mem_ball] at i j
  linarith only [dist_triangle x z y,dist_comm z y,i,j]

lemma round_near (a : SliceControl k) (h : X ∈ separated n) (P : Fin n → Label) :
    Tendsto (fun v : Locations n × Observation 1 n =>
      localRead k P v.2 - localRead k P (rounded v.2.grid v.1))
      ((𝓝 X.2) ×ˢ approach fieldNode X) (𝓝 0) := by
  let H := (𝓝 X.2) ×ˢ approach (fieldNode (R:=1)) X
  let w := fun v : Locations n × Observation 1 n => v.2.grid
  let x : Marks w n := ⟨fun v => v.2.node,fun v => v.2.turns⟩
  let y : Marks w n := ⟨fun v => (rounded (w v) v.1).node,fun v => (rounded (w v) v.1).turns⟩
  have t : x.Approaches H X := by
    change Tendsto (Prod.snd : Locations n × Observation 1 n → _) H _
    exact tendsto_snd
  have l : y.Approaches H X := round_limit (X:=X) (A:=Prod.fst) h.1 (x.thermal t) tendsto_fst
  exact same_grid (x:=x) (y:=y) (H:=H) a h P t l

def FixedLocations (k : ℤ) (L : Period) (P : Fin n → Label) (A : Locations n) :=
  ∃ z, Tendsto (fun w => localRead k P (rounded w A)) (approach thermalNode L) (𝓝 z)

theorem dense_suffices (a : SliceControl k) (h : X ∈ separated n) (P : Fin n → Label)
    (d : ∃ᶠ A in 𝓝 X.2, FixedLocations k X.1 P A) :
    ∃ z, Tendsto (localRead k P) (approach fieldNode X) (𝓝 z) := by
  letI := field_samples (R:=1) one_pos X h
  have v : Tendsto (fun o : Observation 1 n => o.grid) (approach fieldNode X)
      (approach thermalNode X.1) := by
    have t : Tendsto (fieldNode (R:=1)) (approach fieldNode X) (𝓝 (0,X)) := tendsto_comap
    exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds t.snd_nhds.fst_nhds)
  refine complete_limit (H:=approach fieldNode X) (F:=localRead k P) (y:=X.2) (G:=fun A o => localRead k P (rounded o.grid A)) (round_near a h P) ?_
  apply d.mono
  rintro A ⟨z,b⟩
  exact ⟨z,b.comp v⟩


end YMCS.Marked.XJ.Match
end

/-! ## Times -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def distinctTimes (n : ℕ) : Set (Locations n) :=
  {A | Function.Injective (fun i => Int.fract (A i 2))}

lemma strict_clear (h : L ∈ sizes) {A : Locations n} (t : A ∈ distinctTimes n) :
    (L,A) ∈ separated n :=
  ⟨h,fun _ _ e => ⟨2,fun z g => e (t (Int.fract_eq_fract.mpr ⟨z,g⟩))⟩⟩

def spreadTime (A : Locations n) (t : ℝ) (i : Fin n) (j : Axis) :=
  A i j + (if j = 2 then (i.val:ℝ) else 0)*t

lemma time_spread_limit (A : Locations n) :
    Tendsto (spreadTime A) (𝓝[>] 0) (𝓝 A) := by
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    simpa only [mul_zero,add_zero,spreadTime] using
      (v.const_mul (if j = 2 then (i.val:ℝ) else 0)).const_add (A i j)

lemma separated_times (A : Locations n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), spreadTime A t ∈ distinctTimes n := by
  let q (i : Fin n) (t : ℝ) := Int.fract (A i 2) + (i.val:ℝ)*t
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have z (i : Fin n) : Tendsto (q i) (𝓝[>] 0) (𝓝 (Int.fract (A i 2))) := by
    simpa only [mul_zero,add_zero] using (v.const_mul (i.val:ℝ)).const_add (Int.fract (A i 2))
  have m (i : Fin n) : ∀ᶠ t in 𝓝[>] (0:ℝ), Int.fract (spreadTime A t i 2) = q i t := by
    have l : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [l,(z i).eventually (gt_mem_nhds (Int.fract_lt_one _))] with t b h
    have e : spreadTime A t i 2 = q i t + ⌊A i 2⌋ := by
      simp only [spreadTime,q,Int.fract,if_true];ring
    have y : 0 ≤ q i t := add_nonneg (Int.fract_nonneg _) (by positivity)
    rw [e,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨y,h⟩]
  suffices g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Fin n, i ≠ j →
      Int.fract (spreadTime A t i 2) ≠ Int.fract (spreadTime A t j 2) from
    g.mono (fun t h _ _ e => by_contra fun d => h _ _ d e)
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases w : Int.fract (A i 2) = Int.fract (A j 2)
  · have l : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [l,m i,m j] with t g a b h
    rw [a,b]
    unfold q;rw [w]
    exact fun e => h (Fin.ext (Nat.cast_injective (mul_right_cancel₀ g.ne' (add_left_cancel e))))
  filter_upwards [m i,m j,((z i).sub (z j)).eventually_ne (sub_ne_zero.mpr w)] with t a b c _
  rw [a,b]
  exact sub_ne_zero.mp c

theorem countable_locations (n : ℕ) :
    ∃ D : Set (Locations n), D ⊆ distinctTimes n ∧ D.Countable ∧ Dense D := by
  have h : Dense (distinctTimes n) := fun x =>
    mem_closure_iff_frequently.mpr ((time_spread_limit x).frequently (separated_times x).frequently)
  exact h.exists_countable_dense_subset


end YMCS.Marked.XJ.Match
end

/-! ## FixedCriterion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def DiscreteLimits (k : ℤ) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ sizes, ∀ A ∈ D n, FixedLocations k L P A

def SampleLists (D : ∀ n, Set (Locations n)) :=
  ∀ n, D n ⊆ distinctTimes n ∧ (D n).Countable ∧ Dense (D n)

theorem sample_lists_exist : ∃ D, SampleLists D :=
  Classical.axiomOfChoice countable_locations

lemma grid_required (a : SeparatedProducts k) {D : ∀ n, Set (Locations n)}
    (v : SampleLists D) : DiscreteLimits k D := by
  intro n y P L h A q
  obtain ⟨z,t⟩ := a n y P (L,A) (strict_clear h ((v n).1 q))
  exact ⟨z,t.comp (round_limit (w:=id) (X:=(L,A)) (A:=fun _ => A) h tendsto_id
    tendsto_const_nhds)⟩

theorem split_criterion (k : ℤ) {D : ∀ n, Set (Locations n)} (v : SampleLists D) :
    SeparatedProducts k ↔ SliceControl k ∧ DiscreteLimits k D := by
  refine ⟨fun a => ⟨control_required (replicas_required a),grid_required a v⟩,?_⟩
  rintro ⟨a,b⟩ n l P X h
  have u : ∃ᶠ A in 𝓝 X.2, A ∈ D n :=
    mem_closure_iff_frequently.mp ((v n).2.2 X.2)
  exact dense_suffices a h P (u.mono (b n l P X.1 h.1))

/-- A reduction of the exact fixed-torus target to one set of
positive bounds and continuity tests on a single slice and one countable set of
prescribed roundings per volume. No parity constraint on the original meshes. -/
theorem fixed_torus_criterion (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    {D : ∀ n, Set (Locations n)} (v : SampleLists D) :
    FixedTorusLimit g k R ↔ SliceControl k.natAbs ∧ DiscreteLimits k.natAbs D :=
  (Orbit.centered_criterion k a b).trans (split_criterion _ v)


end YMCS.Marked.XJ.Match
end

/-! ## OneMove -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


namespace Marks
def model (w : α → Mesh 1) (X : Samples n) : Marks w n :=
  ⟨fun u => (rounded (w u) X.2).node,fun u => (rounded (w u) X.2).turns⟩

lemma model_limit (h : X.1 ∈ sizes) (t : Tendsto w H (approach thermalNode X.1)) :
    (model w X).Approaches H X :=
  round_limit (X:=X) (A:=fun _ => X.2) h t tendsto_const_nhds

def blendSites (x y : Marks w n) (S : Finset (Fin n)) : Marks w n :=
  ⟨fun u i => if i ∈ S then x.loc u i else y.loc u i,
   fun u i => if i ∈ S then x.wind u i else y.wind u i⟩

lemma blend_limit {x y : Marks w n} (a : x.Approaches H X) (b : y.Approaches H X)
    (S : Finset (Fin n)) : (blendSites x y S).Approaches H X := by
  have t := tendsto_comap_iff.mp (x.thermal a)
  refine tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds (t.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  by_cases q : i ∈ S
  · simpa only [blendSites,if_pos q,obs] using x.sample_at a i j
  simpa only [blendSites,if_neg q,obs] using y.sample_at b i j

def agreesExcept (x y : Marks w n) (j : Fin n) :=
  ∀ u i, i ≠ j → x.loc u i = y.loc u i ∧ x.wind u i = y.wind u i

end Marks

def changeNorm (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) :=
  rpDistance (beta 1 (w u).a) k (sliceValue k h p P S x false u) (sliceValue k h p P S y false u)

def OneMove (k : ℤ) : Prop :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) {ρ : ℝ} (p : 0 < ρ)
    (P : Fin n → Label) {S : Finset (Fin n)}, Slice X S →
    (∃ M : ℝ, ∀ᶠ o : Mesh 1 in approach thermalNode X.1, normRP (beta 1 o.a) k
      (sliceValue k h.1 p P S (Marks.model id X) false o) ≤ M) ∧
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x y : Marks w n},
      x.Approaches H X → y.Approaches H X → ∀ j, x.agreesExcept y j →
      Tendsto (changeNorm k h.1 p P S x y) H (𝓝 0)

lemma single_required (a : SliceControl k) : OneMove k := by
  intro n X h ρ p P S s
  have v := Marks.model_limit (X:=X) (w:=id) h.1 tendsto_id
  refine ⟨(a h p P s v v).1,?_⟩
  intro α H w x y t l _ _
  exact (a h p P s t l).2


end YMCS.Marked.XJ.Match
end

/-! ## SliceEarly -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y z : Marks w n}

lemma slice_early (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, Early (edge_cut ρ (w u)) (sliceValue k h p P S x false u) := by
  filter_upwards [x.time_valid p t] with u q
  refine ⟨slice_cont ..,fun U => ?_⟩
  unfold sliceValue piece
  apply prod_congr rfl
  intro i _
  let a := x.positions X ρ u i
  have b : a 2 ≤ 2*blocks ρ (w u) := (q i).2
  have r : LinkRP.margin (2*blocks ρ (w u)+8) 2 (onAux ρ (w u) a) := by
    unfold LinkRP.margin
    rw [aux_time _ _ _ b]
    omega
  have e := early_center (beta 1 (w u).a) k
    ((localList (w u) P i).supported (edge_cut ρ (w u)) r)
  change Early _ ((LeafTest.curvature (w u).a (beta 1 (w u).a) (P i)).centered _ _ _) at e
  rw [LeafTest.curvature_eq] at e
  exact e.2 U

lemma rp_triangle {A B C : Field N → ℂ} (f : Early e A) (g : Early e B)
    (t : Early e C) (b : 0 ≤ β) (k : ℤ) :
    rpDistance β k A C ≤ rpDistance β k A B + rpDistance β k B C := by
  have h := norm_sum b k (f.sub t) (f.sub g)
  have z : (fun U => A U - C U - (A U - B U)) = (fun U => B U - C U) := by
    funext U; ring
  rw [z] at h
  exact h

lemma link_changes (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n))
    (a : x.Approaches H X) (b : y.Approaches H X) (c : z.Approaches H X)
    (t : Tendsto (changeNorm k h p P S x y) H (𝓝 0))
    (l : Tendsto (changeNorm k h p P S y z) H (𝓝 0)) :
    Tendsto (changeNorm k h p P S x z) H (𝓝 0) := by
  have v := t.add l
  rw [zero_add] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [slice_early k h p P S a,slice_early k h p P S b,slice_early k h p P S c]
    with u f g d
  exact rp_triangle f g d (beta_pos (w u)).le k


end YMCS.Marked.XJ.Match
end

/-! ## SingleTest -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {x y : Marks w n}

theorem OneMove.all (a : OneMove k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (s : Slice X S) (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (changeNorm k h.1 p P S x y) H (𝓝 0) := by
  let Z := Marks.blendSites x y
  have m (T : Finset (Fin n)) :
      Tendsto (changeNorm k h.1 p P S (Z T) y) H (𝓝 0) := by
    induction T using Finset.induction_on with
    | empty =>
      have e : Z ∅ = y := by simp [Z,Marks.blendSites]
      rw [e]
      have g : changeNorm k h.1 p P S y y = fun _ => 0 := by
        funext u
        simp only [changeNorm,rpDistance,sub_self,normRP,innerRP,zero_mul,
          normalized (beta_pos (w u)).le,Complex.zero_re,Real.sqrt_zero]
      rw [g];exact tendsto_const_nhds
    | @insert i T _ ih =>
      have b := Marks.blend_limit t l (insert i T)
      have c := Marks.blend_limit t l T
      refine link_changes k h.1 p P S b c l ((a h p P s).2 b c i ?_) ih
      intro u j e
      simp [Z,Marks.blendSites,e]
  have e : Z univ = x := by simp [Z,Marks.blendSites]
  exact e ▸ m univ

theorem one_move_iff (k : ℤ) : SliceControl k ↔ OneMove k := by
  refine ⟨single_required,?_⟩
  intro a n X h ρ p P S s α H w x y t l
  refine ⟨?_,a.all h p P s t l⟩
  have v := x.thermal t
  have f := Marks.model_limit (X:=X) h.1 v
  obtain ⟨M,b⟩ := (a h p P s).1
  have z := a.all h p P s t f
  refine ⟨M+1,?_⟩
  filter_upwards [v.eventually b,z.eventually (gt_mem_nhds zero_lt_one),
    slice_early k h.1 p P S t,slice_early k h.1 p P S f] with u e d r q
  exact (norm_sum (beta_pos (w u)).le k r q).trans (add_le_add e d.le)

theorem reduced_target (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    {D : ∀ n, Set (Locations n)} (v : SampleLists D) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ DiscreteLimits k.natAbs D := by
  rw [fixed_torus_criterion k a b v,one_move_iff]


end YMCS.Marked.XJ.Match
end

/-! ## Singleton -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest

def singlePoint (L : Period) : Samples 1 := (L,fun _ _ => 0)

lemma one_clear (h : L ∈ sizes) : singlePoint L ∈ separated 1 :=
  ⟨h,fun i j d => False.elim (d (Subsingleton.elim i j))⟩

lemma one_slice (L : Period) : Slice (singlePoint L) univ :=
  fun _ _ _ _ => rfl

lemma one_tick (L : Period) (ρ : ℝ) (o : Mesh 1) :
    (Marks.model id (singlePoint L)).positions (singlePoint L) ρ o 0 2 = blocks ρ o := by
  simp [Marks.time_index,Marks.tickShift,Marks.clockIndex,Marks.model,rounded,
    singlePoint,snap,ticks,phaseOf]

lemma one_value (h : L ∈ sizes) (p : 0 < ρ) (k : ℤ) (s : Detector) (o : Mesh 1) :
    normRP (beta 1 o.a) k
      (sliceValue k (one_clear h).1 p (fun _ => s.label) univ
        (Marks.model id (singlePoint L)) false o) = sharpAt k ρ o (Qtest o s) := by
  unfold sliceValue piece
  simp only [Fintype.prod_unique,Marks.twinMark,Bool.false_eq_true,if_false]
  let a := (Marks.model id (singlePoint L)).positions (singlePoint L) ρ o 0
  have y := (Qtest o s).edge_size (beta 1 o.a) k (N:=shortShape ρ o) (x:=a) (one_tick L ρ o)
  rw [Qtest,curvature_eq] at y
  exact y

theorem OneMove.single (a : OneMove k) (h : L ∈ sizes) (p : 0 < ρ) (s : Detector) :
    ∃ M, ∀ᶠ w : Mesh 1 in approach thermalNode L, sharpAt k ρ w (Qtest w s) ≤ M := by
  obtain ⟨M,t⟩ := (a (one_clear h) p (fun _ => s.label) (one_slice L)).1
  refine ⟨M,?_⟩
  filter_upwards [t] with w v
  rw [← one_value h p k s]
  exact v

lemma sharp_rev (k : ℤ) (ρ : ℝ) (o : Mesh 1) (A B : LeafTest) :
    sharpAt k ρ o (A.sub B) = sharpAt k ρ o (B.sub A) := by
  unfold sharpAt size
  rw [center_sub,center_sub]
  have v {ι : Type} (f g : ι → ℂ) : (fun u => f u - g u) = fun u => (-1:ℂ)*(g u - f u) := by
    funext u;ring
  rw [show (fun U => A.centered (beta 1 o.a) k (edge (shortShape ρ o) (blocks ρ o)) U -
      B.centered (beta 1 o.a) k (edge (shortShape ρ o) (blocks ρ o)) U) = _ from
    v (ι:=Field (shortShape ρ o)) _ _,normRP_mul,norm_neg,norm_one,one_mul]


end YMCS.Marked.XJ.Match
end

/-! ## RoundClear -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


lemma enough_room (o : Mesh 1) (p : 0 < ρ) (m : o.a < ρ/2) :
    4*blocks (ρ/8) o+10 ≤ width (blocks ρ o) := by
  have z := o.pos
  have g := Nat.floor_le (show 0 ≤ ρ/8/o.a by positivity)
  have t := Nat.lt_floor_add_one (ρ/o.a)
  have v : 8 * ⌊ρ/8/o.a⌋₊ < ⌊ρ/o.a⌋₊+1 := by
    have w : (8:ℝ)*⌊ρ/8/o.a⌋₊ < (⌊ρ/o.a⌋₊:ℝ)+1 := by
      linarith [show 8*(ρ/8/o.a)=ρ/o.a by ring]
    exact_mod_cast w
  unfold width Shell.blocks
  have h : 2 ≤ ⌊ρ/o.a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ z];push_cast;linarith)
  omega

lemma gap_mod {m : ℕ} [NeZero m] (i j d : ℕ) (b : j+d ≤ m) (a : i+d ≤ m)
    (v : i+d ≤ j ∨ j+d ≤ i) : d ≤ ((i:ZMod m) - (j:ZMod m)).val := by
  by_cases p : j ≤ i
  · rw [← Nat.cast_sub p,ZMod.val_natCast]
    rcases Nat.eq_zero_or_pos d with e|e
    · omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have e : (i:ZMod m) - (j:ZMod m) = ↑(i + m - j) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  rw [e,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem rounded_room (h : L ∈ sizes) {A : Locations n} (v : A ∈ distinctTimes n)
    (b : 2 ≤ n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      TimeClear (blocks ρ o) univ (rounded o A).node := by
  obtain ⟨ρ,p,s⟩ := choose_split (X:=(L,A)) h
  refine ⟨ρ/8,by positivity,?_⟩
  filter_upwards [fits_limit (w:=id) p s tendsto_id,(spacing L).eventually (gt_mem_nhds (half_pos p))] with o f m
  let t := phaseOf (L,A)
  have e := enough_room o p m
  have y (i : Fin n) : ticks o (t i) + width (blocks ρ o) ≤ (o.sides 2).val := by
    have z : landing o (t i) + width (blocks ρ o) ≤ lengthT o - 2*blocks ρ o :=
      (f.1 _ (contains_phase _ i)).2
    unfold landing lengthT at z;omega
  refine ⟨by change _ ≤ (o.sides 2).val; have := y ⟨0,by omega⟩;omega,?_⟩
  intro i _ j _ q
  refine e.trans (gap_mod (ticks o (t i)) (ticks o (t j)) _ (y j) (y i) ?_)
  have d : t i ≠ t j := fun z => q (v z)
  rcases le_total (landing o (t i)) (landing o (t j)) with u|u
  · left
    have z := f.2 _ (contains_phase _ i) _ (contains_phase _ j) d u
    change landing o (t i) + width (blocks ρ o) ≤ landing o (t j) at z
    unfold landing at z;omega
  right
  have z := f.2 _ (contains_phase _ j) _ (contains_phase _ i) d.symm u
  change landing o (t j) + width (blocks ρ o) ≤ landing o (t i) at z
  unfold landing at z;omega


end YMCS.Marked.XJ.Match
end

/-! ## TransferCurrents -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest

/-- An orientation for each clover label. -/
structure Prescription where
  pick : Label → Detector
  valid : ∀ p, (pick p).label = p

def direct : Prescription := ⟨forward,fun _ => rfl⟩
def reverseOrder : Prescription := ⟨backward,fun _ => rfl⟩

def Tracks (k : ℤ) (F : Prescription) : Prop :=
  ∀ L ∈ sizes, ∀ ρ : ℝ, 0 < ρ → ∀ p : Label, Tendsto
    (fun w => sharpAt k ρ w (Rtest k w (F.pick p))) (approach thermalNode L) (𝓝 0)

def roundedCurrent (k : ℤ) (F : Prescription) (P : Fin n → Label) (A : Locations n) (o : Mesh 1) :=
  currentMoment k o univ (rounded o A).node (F.pick ∘ P)

def discreteCurrents (k : ℤ) (F : Prescription) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ sizes, ∀ A ∈ D n,
    ∃ z, Tendsto (roundedCurrent k F P A) (approach thermalNode L) (𝓝 z)

theorem round_matching (c : OneMove k) {F : Prescription} (r : Tracks k F)
    (b : 2 ≤ n) (P : Fin n → Label) (h : L ∈ sizes) {A : Locations n} (q : A ∈ distinctTimes n) :
    Tendsto (fun o => roundedCurrent k F P A o - localRead k P (rounded o A)) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨ρ,p,z⟩ := rounded_room h q b
  let Q := fun o i => Qtest o (F.pick (P i))
  let J := fun o i => Jtest k o (F.pick (P i))
  let E := fun o i => sharpAt k ρ o (Rtest k o (F.pick (P i)))
  choose B f using fun i => c.single h p (F.pick (P i))
  have u : ∀ᶠ o in approach thermalNode L, ∀ i ∈ univ, sharpAt k ρ o (Q o i) ≤ ∑ j, |B j| := by
    rw [eventually_all_finset]
    intro i m
    filter_upwards [f i] with o t
    exact t.trans ((le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (B j)) m))
  have v : ∀ᶠ o in approach thermalNode L, ∀ i ∈ univ,
      sharpAt k ρ o ((J o i).sub (Q o i)) ≤ ∑ j, E o j := by
    refine Eventually.of_forall fun o i m => ?_
    rw [sharp_rev]
    exact single_le_sum (f:=E o) (fun j _ => sharp_nn ..) m
  have t : Tendsto (fun o => ∑ i, E o i) (approach thermalNode L) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ
      (fun i _ => r L h ρ p (P i))
  have l := all_orders k h p (w:=id) tendsto_id (fun o => (rounded o A).node) J Q z u v t
  refine l.congr fun o => congrArg (roundedCurrent k F P A o - ·) ?_
  unfold trial Q Qtest centeredProduct
  simp only [id_eq,curvature_eq,F.valid]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## Route -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {F : Prescription} {D : ∀ n, Set (Locations n)}

lemma exchange_limit {A B : α → ℂ} (t : Tendsto (fun i => A i - B i) H (𝓝 0)) :
    (∃ z, Tendsto A H (𝓝 z)) ↔ ∃ z, Tendsto B H (𝓝 z) := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,by simpa only [sub_sub_cancel,sub_zero] using h.sub t⟩
  rintro ⟨z,h⟩
  exact ⟨z,by simpa only [sub_add_cancel,zero_add] using t.add h⟩

theorem swap_dense (c : OneMove k) (r : Tracks k F) (d : SampleLists D) :
    discreteCurrents k F D ↔ DiscreteLimits k D := by
  constructor
  · intro a n b P L h A q
    exact (exchange_limit (A:=roundedCurrent k F P A)
      (B:=fun o => localRead k P (rounded o A)) (round_matching c r b P h ((d n).1 q))).mp
        (a n b P L h A q)
  intro a n b P L h A q
  exact (exchange_limit (A:=roundedCurrent k F P A)
    (B:=fun o => localRead k P (rounded o A)) (round_matching c r b P h ((d n).1 q))).mpr
      (a n b P L h A q)

/-- Conditional route to the original fixed-torus problem through one
chosen current per label. It suffices to compare single-insertion norms,
bound canonical slices, control one-site motions there, and obtain the
limits of the prescribed distinct-time current readings. -/
theorem through_currents (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    (d : SampleLists D) (r : Tracks k.natAbs F) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ discreteCurrents k.natAbs F D := by
  rw [reduced_target k a b d]
  exact and_congr_right (fun c => (swap_dense c r d).symm)

theorem track_window (k : ℤ) (F : Prescription)
    (t : ∀ L ∈ sizes, ∀ ρ : ℝ, 0 < ρ → ∀ p : Label, Tendsto
      (fun w => readingAt k ρ w (Rtest k w (F.pick p))) (approach thermalNode L) (𝓝 0)) :
    Tracks k F := fun L h ρ p v =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (t L h ρ p v)
    (fun _ => sharp_nn ..) (fun _ => sharp_window ..)


end YMCS.Marked.XJ.Match
end

/-! ## Vary -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {T : Mat I} {c : ℝ}

def discount (z : ℝ) (t : ℕ) := Real.exp (-Real.log z / (t:ℝ))

lemma discount_pos (z : ℝ) (t : ℕ) : 0 < discount z t := Real.exp_pos _

lemma discount_unit {z : ℝ} (p : 0 < z) (b : 0 < t) :
    discount z t ^ t * z = 1 := by
  rw [discount,← Real.exp_nat_mul,show (t:ℝ) * (-Real.log z / t) = -Real.log z by field_simp,
    Real.exp_neg,Real.exp_log p,inv_mul_cancel₀ p.ne']

lemma eigen_contract (a : Cut.Frame T) (b : 0 < t)
    {z : ℝ} (p : 0 < z) (q : (T^t).trace.re = z) (i : I) :
    discount z t * a.e i ≤ 1 := by
  rw [a.trace,Complex.ofReal_re] at q
  apply le_of_pow_le_pow_left₀ b.ne' zero_le_one
  rw [one_pow,mul_pow]
  refine le_trans ?_ (discount_unit p b).le
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (discount_pos _ _).le _)
  rw [← q]
  exact single_le_sum (f:=fun j => a.e j ^ t) (fun j _ => pow_nonneg (a.nn j) t) (mem_univ i)

lemma trace_order (a : Cut.Frame T) (b : 0 ≤ c) (q : ∀ i, c * a.e i ≤ 1) (A : Mat I)
    (g : m ≤ n) :
    ‖(c:ℂ)^m * (A*T^m).trace - (c:ℂ)^n * (A*T^n).trace‖ ≤
      ‖A‖ * (c^m * (T^m).trace.re - c^n * (T^n).trace.re) := by
  rw [read_trace a,read_trace a,a.trace,a.trace,Complex.ofReal_re,Complex.ofReal_re,
    mul_sum,mul_sum,← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have v := entry_op (a.Uᴴ * A * a.U) i i
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit a),
    CStarRing.norm_mem_unitary_mul _ (frame_star a)] at v
  have u := sub_nonneg.mpr (pow_le_pow_of_le_one (mul_nonneg b (a.nn i)) (q i) g)
  rw [mul_pow,mul_pow] at u
  rw [mul_left_comm,mul_left_comm ((c:ℂ)^n),← mul_sub,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg u]
  exact mul_le_mul_of_nonneg_right v u



lemma trace_variation (a : Cut.Frame T) (b : 0 ≤ c) (q : ∀ i, c * a.e i ≤ 1) (A : Mat I)
    (m n : ℕ) :
    ‖(c:ℂ)^m * (A*T^m).trace - (c:ℂ)^n * (A*T^n).trace‖ ≤
      ‖A‖ * |c^m * (T^m).trace.re - c^n * (T^n).trace.re| := by
  rcases le_total m n with g|g
  · exact (trace_order a b q A g).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))
  rw [norm_sub_rev,abs_sub_comm]
  exact (trace_order a b q A g).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))

lemma disc_ratio {Z : Shape → ℝ} (a : 0 < Z (dim s u v)) (t : ℕ) :
    Real.exp (resizeLog Z t s u v) = discount (Z (dim t u v)) t ^ s * Z (dim s u v) := by
  rw [resizeLog,discount,← Real.exp_nat_mul,Real.exp_sub,Real.exp_log a,
    show (s:ℝ) * (-Real.log (Z (dim t u v)) / t) =
      -((s:ℝ)/t * Real.log (Z (dim t u v))) by ring,Real.exp_neg,div_eq_inv_mul]


end YMCS.Marked.XJ.Match
end

/-! ## Discount -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


variable {j : ℕ}

lemma discounted_factor (k : ℤ) (β : ℝ) (j t u v m : ℕ) :
    (discount (Chart.signedSum β k.natAbs j (dim t u v)) t ^ m)^2 * factor β k j t u v m = 1 := by
  rw [discount,factor,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_eq_one_iff]
  push_cast
  ring

lemma discounted_cost {x : ℝ}
    (p : x^2 ≤ D * factor β k j t u v m) :
    (discount (Chart.signedSum β k.natAbs j (dim t u v)) t ^ m * x)^2 ≤ D := by
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,discounted_factor,mul_one]

lemma discounted_measure (k : ℤ) {z : ℝ} (a : 0 < z) (c : ℝ) (X : ℂ) (m s : ℕ) :
    (↑(c^(m+s)*z):ℂ) * oriented k (X/z) = oriented k ((c:ℂ)^m*((c:ℂ)^s*X)) := by
  have p : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne'
  unfold oriented
  split <;> simp only [Complex.ofReal_mul,Complex.ofReal_pow,pow_add,map_mul,map_pow,map_div₀,
    Complex.conj_ofReal] <;> field_simp

namespace Reader
variable (A : Reader β k j u v)

lemma disc_read (b : 0 ≤ β) (t m s : ℕ) (P : Device) :
    let Z := Chart.signedSum β k.natAbs j
    let c := (discount (Z (dim t u v)) t:ℂ)
    (↑(Real.exp (resizeLog Z t (m+s) u v)):ℂ) * A.scalarAt m s P =
    oriented k (c^m*(c^s*(A.matAt P * A.H.T^s).trace)) := by
  dsimp only
  rw [disc_ratio (signed_pos b _ _ _),scalarAt,measureAt,discounted_measure _ (signed_pos b _ _ _)]

end Reader


end YMCS.Marked.XJ.Match
end

/-! ## PriceVariation -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}
variable {F G : Input → ℂ} {P Q : Device}


namespace Reader
variable {j : ℕ} (A : Reader β k j u v)

theorem vary (b : 0 ≤ β) (p : 0 < t) (g : 0 < s) (h : 0 < l) (P : Device)
    (w : ‖A.matAt P‖^2 ≤ D * factor β k j t u v m) :
    let Z := Chart.signedSum β k.natAbs j
    let y := fun n => Real.exp (resizeLog Z t n u v)
    ‖(y (m+s):ℂ)*A.scalarAt m s P - (y (m+l):ℂ)*A.scalarAt m l P‖^2 ≤
      D * (y s - y l)^2 := by
  let Z := Chart.signedSum β k.natAbs j
  let c := discount (Z (dim t u v)) t
  have e := A.exactRead.2.1
  have z : (A.H.T^t).trace.re = Z (dim t u v) := by rw [e t p,Complex.ofReal_re]
  have q := Cut.frame A.H.positive
  have r : 0 ≤ c := (discount_pos ..).le
  have f := trace_variation q r (eigen_contract q p (signed_pos b _ _ _) z) (A.matAt P) s l
  rw [e s g,e l h,Complex.ofReal_re,Complex.ofReal_re] at f
  dsimp only
  rw [A.disc_read b,A.disc_read b,← orient_sub,orient_norm,← mul_sub,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg r,disc_ratio (signed_pos b _ _ _),
    disc_ratio (signed_pos b _ _ _)]
  refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg r _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left f (pow_nonneg r _)) 2).trans ?_
  rw [← mul_assoc,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (discounted_cost w) (sq_nonneg _)

end Reader

def weight (β : ℝ) (k : ℤ) (t u v s : ℕ) := Real.exp (penalty β k t s u v)

def normalTrace (β : ℝ) (k : ℤ) (t u v s : ℕ) (F : Input → ℂ) :=
  (weight β k t u v s:ℂ) * expectation β k (pullTest (dim s u v) F)

theorem Estimate.variation (a : Estimate β k t u v m F D) (b : 0 ≤ β) (p : 0 < t)
    (g : 0 < s) (h : 0 < l) :
    ‖normalTrace β k t u v (m+s) F - normalTrace β k t u v (m+l) F‖^2 ≤
      D * (weight β k t u v s - weight β k t u v l)^2 := by
  obtain ⟨P,x,f⟩ := a
  let A := choose b k u v
  obtain ⟨c,z,d⟩ := f A
  have y := ((penalty_limit b k t (m+s) u v).rexp.ofReal.mul (x.trace_limit b g A)).sub
    ((penalty_limit b k t (m+l) u v).rexp.ofReal.mul (x.trace_limit b h A))
  exact le_of_tendsto_of_tendsto' (y.norm.pow 2)
    (z.mul (((penalty_limit b k t s u v).rexp.sub (penalty_limit b k t l u v).rexp).pow 2))
    (fun j => (A j).vary b p g h P (d j))


end YMCS.Marked.XJ.Match
end

/-! ## WeightLimits -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable (T R C B J K : Arm w H)


def weights (k : ℤ) (i : α) : ℝ :=
  weight (beta 1 (w i).a) k (T.len i) (C.len i) (B.len i) (R.len i)

lemma equal_weights (k : ℤ) (p : Tendsto (fun i => (w i).a) H (𝓝 0))
    (e : R.size = J.size) :
    ∃ x : ℝ, 0 < x ∧ Tendsto (weights T R C B k) H (𝓝 x) ∧
      Tendsto (weights T J C B k) H (𝓝 x) := by
  obtain ⟨y,b⟩ := balance_limit k (rect_pos R C B) zero_lt_one
  obtain ⟨z,q⟩ := balance_limit k (rect_pos T C B) zero_lt_one
  have g (M : Arm w H) (f : R.size = M.size) :
      Tendsto (weights T M C B k) H (𝓝 (Real.exp (y - R.size / T.size * z))) := by
    have r : rect_size M C B = rect_size R C B := by unfold rect_size;rw [f]
    have x := rect_limit M C B p
    rw [r] at x
    have d : Tendsto (fun j => (M.len j:ℝ) / T.len j) H (𝓝 (M.size / T.size)) := by
      exact (M.reaches.div T.reaches T.pos.ne').congr fun j =>
        mul_div_mul_left _ _ (w j).pos.ne'
    rw [← f] at d
    exact ((b.comp x).sub (d.mul (q.comp (rect_limit T C B p)))).rexp.congr
      fun j => congrArg Real.exp (penalty_eq T M C B k j).symm
  exact ⟨_,Real.exp_pos _,g R rfl,g J e⟩

lemma unit_weights (k : ℤ) (p : Tendsto (fun i => (w i).a) H (𝓝 0))
    (e : T.size = R.size) : Tendsto (weights T R C B k) H (𝓝 1) := by
  obtain ⟨x,_,z,b⟩ := equal_weights T T C B R k p e
  have l : weights T T C B k = fun _ => 1 := by
    funext j
    have a : (T.len j:ℝ) ≠ 0 := by exact_mod_cast (show T.len j ≠ 0 by have := T.big j; omega)
    simp [weights,weight,penalty_eq T T C B k j,div_self a]
  rw [l] at z
  by_cases h : H.NeBot
  · rwa [tendsto_nhds_unique z tendsto_const_nhds] at b
  · obtain rfl := not_neBot.mp h; simp


end YMCS.Marked.XJ.Match
end

/-! ## Nearby -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable (T R C B J K : Arm w H)


def observed (k : ℤ) (F : α → Input → ℂ) (i : α) :=
  expectation (beta 1 (w i).a) k (pullTest (dim (T.len i) (C.len i) (B.len i)) (F i))

lemma remove_weights {f g : α → ℂ} {a b : α → ℝ} (v : Capped H f)
    (p : Tendsto a H (𝓝 1)) (q : Tendsto b H (𝓝 1))
    (t : Tendsto (fun i => (a i:ℂ)*f i - (b i:ℂ)*g i) H (𝓝 0)) :
    Tendsto (fun i => f i - g i) H (𝓝 0) := by
  have z := q.ofReal.sub p.ofReal
  rw [sub_self] at z
  have r := (t.add (v.small z)).div q.ofReal (by simp)
  rw [zero_add,zero_div] at r
  refine r.congr' ?_
  filter_upwards [q.eventually (lt_mem_nhds zero_lt_one)] with i h
  have d : (b i:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  apply (div_eq_iff d).mpr
  ring

theorem nearby_periods (k : ℤ) (p : Tendsto (fun i => (w i).a) H (𝓝 0))
    (e : T.size = R.size) (f : J.size = K.size)
    (F : α → Input → ℂ) (m : α → ℕ)
    (h : ∀ᶠ i in H, T.len i = m i + J.len i ∧ R.len i = m i + K.len i ∧
      ∃ c ≤ D, Estimate (beta 1 (w i).a) k (T.len i) (C.len i) (B.len i) (m i) (F i) c) :
    Capped H (observed T C B k F) ∧
    Tendsto (fun i => observed T C B k F i - observed R C B k F i) H (𝓝 0) := by
  obtain ⟨x,_,y,z⟩ := equal_weights T J C B K k p f
  have v : Capped H (observed T C B k F) := by
    have l := (y.pow 2).const_mul D
    refine ⟨Real.sqrt (D * x^2 + 1),?_⟩
    filter_upwards [h,l.eventually (gt_mem_nhds (lt_add_one _))] with i g b
    obtain ⟨a,_,c,t,r⟩ := g
    have s := r.finish (beta_pos _).le a (by have := J.big i;omega)
    rw [two_mul, Real.exp_add, ← pow_two] at s
    exact Real.le_sqrt_of_sq_le (s.trans ((mul_le_mul_of_nonneg_right t (sq_nonneg _)).trans b.le))
  refine ⟨v,remove_weights v (unit_weights T T C B k p rfl) (unit_weights T R C B k p e) ?_⟩
  have l := ((y.sub z).pow 2).const_mul D
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at l
  refine limit_of_squares ?_ l
  filter_upwards [h] with i g
  obtain ⟨a,b,c,t,r⟩ := g
  have q := r.variation (beta_pos _).le (by have := T.big i;omega)
    (s:=J.len i) (l:=K.len i) (by have := J.big i;omega) (by have := K.big i;omega)
  rw [← a,← b] at q
  exact q.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))


end YMCS.Marked.XJ.Match
end

/-! ## Retain -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


def SameSpace (w o : α → Mesh 1) :=
  ∀ u, (w u).a = (o u).a ∧ ∀ j, j ≠ 2 → (w u).sides j = (o u).sides j

def Marks.transplant (w o : α → Mesh 1) (X : Samples n) : Marks o n :=
  ⟨fun u i j => if j = 2 then ↑(ticks (w u) (phaseOf X i)) else snap ((o u).sides j) (X.2 i j),
    fun _ i j => ⌊X.2 i j⌋⟩

lemma transplanted (h : X.1 ∈ sizes) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode X.1)) (e : SameSpace w o) :
    (Marks.transplant w o X).Approaches H X := by
  have t := tendsto_comap_iff.mp z
  refine tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds (t.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  by_cases q : j = 2
  · subst j
    have b := ticks_limit v (show 0 ≤ phaseOf X i from Int.fract_nonneg _)
    have a := period_at z 2
    have f := (b.div a (h 2).ne').add_const (⌊X.2 i 2⌋:ℝ)
    rw [mul_div_cancel_right₀ _ (h 2).ne',phaseOf,Int.fract_add_floor] at f
    refine f.congr' ?_
    filter_upwards [b.eventually_lt a (mul_lt_of_lt_one_left (h 2)
      (show phaseOf X i < 1 from Int.fract_lt_one _))] with u l
    rw [(e u).1] at l
    have g : ticks (w u) (phaseOf X i) < ((o u).sides 2).val := by
      exact_mod_cast lt_of_mul_lt_mul_left l (o u).pos.le
    simp only [Marks.obs,Marks.transplant,Pi.div_apply,if_true,ZMod.val_natCast_of_lt g,
      (e u).1,mul_div_mul_left _ _ (o u).pos.ne']
    rfl
  simpa only [Marks.transplant,Marks.model,if_neg q,Marks.obs,rounded,Torus.sample] using
    (Marks.model o X).sample_at (Marks.model_limit h z) i j

lemma model_clock (X : Samples n) (w : α → Mesh 1) (u : α) (i : Fin n) :
    (Marks.model w X).clockIndex X u i = (ticks (w u) (phaseOf X i):ℤ) := by
  have p : (0:ℝ) < ((w u).sides 2).val := Nat.cast_pos.mpr ((w u).sides 2).pos
  have b : ⌊phaseOf X i * ((w u).sides 2).val⌋₊ < ((w u).sides 2).val := by
    exact_mod_cast (Nat.floor_le (mul_nonneg (Int.fract_nonneg _) p.le)).trans_lt
      (mul_lt_of_lt_one_left p (Int.fract_lt_one (X.2 i 2)))
  simp only [Marks.model,Marks.clockIndex,rounded,sub_self,zero_mul,add_zero,snap,ticks]
  unfold phaseOf at b ⊢
  rw [ZMod.val_natCast_of_lt b]


end YMCS.Marked.XJ.Match
end

/-! ## RetainAddress -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


lemma same_short (e : SameSpace w o) (ρ : ℝ) (u : α) :
    shortShape ρ (w u) = shortShape ρ (o u) := by
  unfold shortShape lengthA lengthB Shell.blocks
  rw [(e u).1,(e u).2 0 (by decide),(e u).2 1 (by decide)]

lemma transplant_address (e : SameSpace w o) (X : Samples n) (ρ : ℝ) (u : α) (i : Fin n) :
    addressed (o u).sides (landing (w u) (phaseOf X i))
      ((Marks.model w X).positions X ρ u i) =
    (Marks.transplant w o X).loc u i + clockStep (o u).sides ((blocks ρ (w u):ℤ)+4) := by
  funext j
  by_cases b : j = 2
  · subst j
    simp only [addressed,Pi.add_apply,LocalPhase.node,Unpaired.advance,if_true,pivot,
      Marks.time_index,Marks.tickShift,model_clock,add_sub_cancel_right,Int.toNat_natCast,
      Marks.transplant,clockStep,Pi.single_eq_same,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
      landing,Nat.cast_add,Nat.cast_one]
    ring
  simp only [addressed,Pi.add_apply,LocalPhase.node,Unpaired.advance,if_neg b,Marks.positions,
    offsets,Pi.sub_apply,clockStep,Pi.single_eq_of_ne b,add_zero,Marks.transplant,
    Marks.model,rounded,pivot]
  rw [(e u).2 j b,ZMod.natCast_zmod_val]
  abel

def commonTest (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label) (S : Finset (Fin n))
    (w : α → Mesh 1) (u : α) :=
  stringTest (phases X) (landing (w u)) (fun j => clusterPort k X ρ P S (Marks.model w X) j u)

def onGrid (o : α → Mesh 1) (k : ℤ) (F : α → Input → ℂ) (u : α) :=
  expectation (beta 1 (o u).a) k (pullTest (o u).sides (F u))

lemma transplant_eq (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode X.1)) (e : SameSpace w o) :
    ∀ᶠ u in H, onGrid o k (commonTest k X ρ P S w) u =
      borrowed k ρ P S (Marks.transplant w o X) u := by
  filter_upwards [z.eventually (wide_eventually h),
    (shorter h p v).eventually (wide_eventually (shorter_pos h p))] with u a b
  change Wide (shortShape ρ (w u)) at b
  let shift := clockStep (o u).sides ((blocks ρ (w u):ℤ)+4)
  rw [borrowed,based_move _ _ _ _ _ _ shift]
  unfold onGrid commonTest basedWord moment
  apply congrArg (expectation _ _)
  funext U
  unfold pullTest stringTest clusterPort
  have y : ∀ i ∈ S, phaseOf X i ∈ phases X := fun i _ => contains_phase _ _
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to y
    (fun i => (localList (o u) P i).based (beta 1 (o u).a) k (shortShape ρ (o u))
      ((Marks.transplant w o X).loc u i + shift) U))
  apply prod_congr rfl
  intro j _
  unfold cluster
  apply prod_congr rfl
  intro i g
  obtain ⟨_,rfl⟩ := mem_filter.mp g
  rw [LeafTest.port_field _ b a,transplant_address e,same_short e,(e u).1]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## ArmRoom -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


def sideArm (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (j : Axis) : Arm w H :=
  ⟨fun u => ((w u).sides j).val,fun u => (w u).counts j,L j,h j,period_at v j⟩

def otherArm (h : L ∈ sizes) (z : Tendsto o H (approach thermalNode L))
    (e : SameSpace w o) : Arm w H :=
  ⟨fun u => lengthT (o u),fun u => (o u).counts 2,L 2,h 2,
    (period_at z 2).congr fun u => by rw [(e u).1];rfl⟩

lemma free_arm (v : Tendsto w H (approach thermalNode L)) {m : α → ℕ}
    (p : 0 < ρ) (l : Tendsto (fun i => (w i).a * (m i:ℝ)) H (𝓝 (L 2 - 2*ρ)))
    (T : Arm w H) (f : T.size = L 2) :
    ∃ J : Arm w H, J.size = 2*ρ ∧ ∀ᶠ i in H, T.len i = m i + J.len i := by
  have q := T.reaches.sub l
  rw [f,sub_sub_cancel] at q
  have b := ((spacing L).comp v).mul_const 2
  rw [zero_mul] at b
  have a : ∀ᶠ i in H, m i + 2 ≤ T.len i := by
    filter_upwards [b.eventually_lt q (by positivity)] with i g
    change (w i).a * 2 < _ at g
    have x : (m i:ℝ) + 2 ≤ T.len i := by
      apply le_of_mul_le_mul_left _ (w i).pos
      linarith only [g]
    exact_mod_cast x
  refine ⟨⟨fun i => max 2 (T.len i - m i), fun _ => le_max_left _ _, 2*ρ, by positivity,?_⟩,
    rfl,?_⟩
  · refine q.congr' ?_
    filter_upwards [a] with i t
    rw [max_eq_right (show 2 ≤ T.len i - m i by omega),Nat.cast_sub (by omega),mul_sub]
  filter_upwards [a] with i t
  omega

lemma occupied_limit (v : Tendsto w H (approach thermalNode X.1))
    (p : 0 < ρ) (s : IsSplit X ρ) (a : (phases X).Nonempty) :
    Tendsto (fun i => (w i).a * (blankSpace ρ (w i):ℝ)) H (𝓝 (X.1 2 - 2*ρ)) := by
  refine ((period_at v 2).sub ((block_limit p v).const_mul 2)).congr' ?_
  obtain ⟨j,y⟩ := a
  filter_upwards [fits_limit p s v] with i t
  have b := t.1 j y
  unfold blankSpace
  rw [Nat.cast_sub (by omega)]
  unfold lengthT
  push_cast
  ring

lemma as_observed (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L))
    (z : Tendsto o H (approach thermalNode L)) (e : SameSpace w o)
    (k : ℤ) (F : α → Input → ℂ) :
    observed (otherArm h z e) (sideArm h v 0) (sideArm h v 1) k F = onGrid o k F := by
  funext u
  simp only [observed,otherArm,sideArm,onGrid,lengthT,(e u).1]
  rw [(e u).2 0 (by decide),
    (e u).2 1 (by decide),identity_dim]


end YMCS.Marked.XJ.Match
end

/-! ## PairedLimits -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def Parallel (H : Filter α) (f g : α → ℂ) : Prop :=
  Capped H f ∧ Tendsto (fun i => f i - g i) H (𝓝 0)

namespace Parallel
variable {f g a b : α → ℂ}

lemma right (x : Parallel H f g) : Capped H g := by
  obtain ⟨⟨M,v⟩,q⟩ := x
  refine ⟨M+1,?_⟩
  filter_upwards [v,Metric.tendsto_nhds.mp q _ one_pos] with i t e
  rw [dist_zero_right] at e
  simpa only [sub_sub_cancel] using (norm_sub_le (f i) (f i-g i)).trans (add_le_add t e.le)

lemma mul (x : Parallel H f g) (y : Parallel H a b) :
    Parallel H (fun i => f i * a i) (fun i => g i * b i) := by
  have h := (x.1.small y.2).add (y.right.small x.2)
  rw [zero_add] at h
  refine ⟨?_,h.congr (fun i => by ring)⟩
  obtain ⟨M,u⟩ := x.1
  obtain ⟨N,v⟩ := y.1
  refine ⟨M*N,?_⟩
  filter_upwards [u,v] with i z w
  rw [norm_mul]
  exact mul_le_mul z w (norm_nonneg _) ((norm_nonneg _).trans z)

lemma prod {F G : ι → α → ℂ} (S : Finset ι) (h : ∀ j, Parallel H (F j) (G j)) :
    Parallel H (fun i => ∏ j ∈ S, F j i) (fun i => ∏ j ∈ S, G j i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,Parallel,sub_self]
    exact ⟨⟨‖(1:ℂ)‖,Eventually.of_forall (fun _ => le_rfl)⟩,tendsto_const_nhds⟩
  | @insert j S f ih =>
    simp only [prod_insert f]
    exact (h j).mul ih

lemma transfer (x : Parallel H f g) (u : f =ᶠ[H] a) (v : g =ᶠ[H] b) :
    Parallel H a b := by
  obtain ⟨⟨M,t⟩,q⟩ := x
  refine ⟨⟨M,?_⟩,q.congr' (u.sub v)⟩
  filter_upwards [u,t] with i y z
  rw [← y]
  exact z

lemma neg (x : Parallel H f g) : Parallel H (fun i => -f i) (fun i => -g i) := by
  obtain ⟨⟨M,v⟩,q⟩ := x
  have b := q.neg
  rw [neg_zero] at b
  refine ⟨⟨M,?_⟩,b.congr (fun i => by ring)⟩
  simpa only [norm_neg] using v

end Parallel


end YMCS.Marked.XJ.Match
end

/-! ## CommonBound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


lemma common_bound (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (P : Fin n → Label) (S : Finset (Fin n))
    (v : Tendsto w H (approach thermalNode X.1)) :
    ∃ D : ℝ, ∀ᶠ i in H, ∃ c ≤ D, Estimate (beta 1 (w i).a) k (lengthT (w i))
      (lengthA (w i)) (lengthB (w i)) (blankSpace ρ (w i)) (commonTest k X ρ P S w i) c := by
  let x := Marks.model w X
  let A := clusterPort k X ρ P S x
  have t := Marks.model_limit (X:=X) h.1 v
  have b (j : ℝ) : ∃ M : ℝ, ∀ᶠ i in H, Legal ρ (w i) j (A j i) ∧
      legNorm k ρ (w i) (A j i) ≤ M := by
    obtain ⟨M,m⟩ := (a h p P (by_time X S j) t t).1
    refine ⟨M,?_⟩
    filter_upwards [port_valid k h.1 p P S t j,m] with i g r
    refine ⟨g,?_⟩
    unfold legNorm A
    rw [port_on_short k h.1 p]
    exact r
  choose M m using b
  have e : ∀ᶠ i in H, ∀ j ∈ phases X, Legal ρ (w i) j (A j i) ∧
      legNorm k ρ (w i) (A j i) ≤ M j := by
    rw [eventually_all_finset]
    exact fun j _ => m j
  obtain ⟨B,_,_,_,d⟩ := pressure_bounds k h.1 p
  refine ⟨∏ j ∈ phases X, M j^2 * B,?_⟩
  filter_upwards [e,v.eventually d,fits_limit p s v] with i f g y
  let z := w i
  let T := lengthT z
  let R := 2 * blocks ρ z + 8
  let β := beta 1 z.a
  let r := Real.exp (penalty β k T (2*(R+1)) (lengthA z) (lengthB z))
  let C := fun j => legNorm k ρ z (A j i)^2 * r
  refine ⟨∏ j ∈ phases X, C j,prod_le_prod
    (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun j q =>
      mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (f j q).2 2) g.1
        (Real.exp_pos _).le (sq_nonneg _)),?_⟩
  refine estimate_string (beta_pos z).le (z.sides 2).pos (phases X)
    (landing z) (fun _ => R+1) (fun j => A j i) C ?_ ?_ y
  · intro j q
    have l := (f j q).1
    obtain ⟨P,W⟩ := code_complex k l.support l.meas l.bounded
    exact W.pay (beta_pos z).le T (lengthA z) (lengthB z)
  obtain ⟨j,q⟩ := u
  have f := y.1 j q
  unfold blankSpace
  omega


end YMCS.Marked.XJ.Match
end

/-! ## LengthBound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


lemma borrowed_parallel (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (P : Fin n → Label) (S : Finset (Fin n))
    (v : Tendsto w H (approach thermalNode X.1)) (z : Tendsto o H (approach thermalNode X.1))
    (e : SameSpace w o) :
    Parallel H (borrowed k ρ P S (Marks.model w X))
      (borrowed k ρ P S (Marks.transplant w o X)) := by
  have b := occupied_limit v p s u
  let T := sideArm h.1 v 2
  let R := otherArm h.1 z e
  obtain ⟨J,j,l⟩ := free_arm v p b T rfl
  obtain ⟨K,g,r⟩ := free_arm v p b R rfl
  obtain ⟨D,f⟩ := common_bound a h p s u P S v
  have d := nearby_periods T R (sideArm h.1 v 0) (sideArm h.1 v 1) J K k ((spacing X.1).comp v)
    rfl (j.trans g.symm) (commonTest k X ρ P S w) (fun i => blankSpace ρ (w i)) (D:=D)
    (l.and (r.and f))
  have m : SameSpace w w := fun _ => ⟨rfl,fun _ _ => rfl⟩
  change Parallel H (observed (otherArm h.1 v m) (sideArm h.1 v 0) (sideArm h.1 v 1) k _)
      (observed (otherArm h.1 z e) (sideArm h.1 v 0) (sideArm h.1 v 1) k _) at d
  rw [as_observed h.1 v v m,as_observed h.1 v z e] at d
  exact d.transfer (long_eq k h.1 p P S (Marks.model_limit h.1 v))
    (transplant_eq k h.1 p P S v z e)

lemma renorm_parallel (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (P : Fin n → Label) (i : Fin n)
    (v : Tendsto w H (approach thermalNode X.1)) (z : Tendsto o H (approach thermalNode X.1))
    (e : SameSpace w o) :
    Parallel H (fun u => renormShift k ρ P i (w u))
      (fun u => renormShift k ρ P i (o u)) := by
  have q := (borrowed_parallel a h p s ⟨_,contains_phase X i⟩ P {i} v z e).neg
  have y {w : α → Mesh 1} (x : Marks w n) :
      (fun u => -borrowed k ρ P {i} x u) =ᶠ[H] (fun u => renormShift k ρ P i (w u)) := by
    refine Eventually.of_forall fun u => ?_
    simpa only [borrowed,basedWord,moment,prod_singleton] using
      mean_correction k ρ P i (w u) (x.loc u i)
  exact q.transfer (y _) (y _)


end YMCS.Marked.XJ.Match
end

/-! ## LengthControl -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


def valueAt (k : ℤ) (X : Samples n) (P : Fin n → Label) (w : Mesh 1) :=
  localRead k P (rounded w X.2)

/-- All site counts may be even or odd. The two mesh families have identical
spacing and spatial side counts. Their time periods have the same physical limit. -/
theorem length_control (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode X.1)) (e : SameSpace w o) :
    Tendsto (fun u => valueAt k X P (w u) - valueAt k X P (o u)) H (𝓝 0) := by
  obtain ⟨ρ,p,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  have l : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,t⟩⟩
  let x := Marks.model w X
  let y := Marks.transplant w o X
  let F := fun (w : α → Mesh 1) (x : Marks w n) (T : Finset (Fin n)) (u : α) =>
    (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) * borrowed k ρ P T x u
  have g (T : Finset (Fin n)) : Parallel H (F w x T) (F o y T) :=
    (Parallel.prod (univ \ T) (fun i => renorm_parallel a h p s P i v z e)).mul
      (borrowed_parallel a h p s l P T v z e)
  have f := tendsto_finsetSum ((univ : Finset (Fin n)).powerset) (fun T _ => (g T).2)
  simp only [sum_const_zero] at f
  have d := same_grid a h P (transplanted h.1 v z e) (Marks.model_limit h.1 z)
  have b := f.add d
  rw [zero_add] at b
  refine b.congr fun u => ?_
  change (∑ T ∈ (univ : Finset (Fin n)).powerset, (F w x T u - F o y T u)) +
    (localRead k P (y.obs u) - valueAt k X P (o u)) =
    localRead k P (x.obs u) - valueAt k X P (o u)
  rw [sum_sub_distrib,exact_recenter k ρ P x,exact_recenter k ρ P y]
  exact sub_add_sub_cancel _ _ _


end YMCS.Marked.XJ.Match
end

/-! ## AllSides -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


def Along (k : ℤ) (j : Axis) :=
  ∀ (n : ℕ) (X : Samples n), X ∈ separated n → 0 < n → ∀ P : Fin n → Label,
    ∀ {α : Type} {H : Filter α} {w o : α → Mesh 1},
    Tendsto w H (approach thermalNode X.1) → Tendsto o H (approach thermalNode X.1) →
    (∀ u, (w u).a = (o u).a ∧ ∀ i, i ≠ j → (w u).sides i = (o u).sides i) →
    Tendsto (fun u => valueAt k X P (w u) - valueAt k X P (o u)) H (𝓝 0)

lemma turning (X : Samples n) (v : Tendsto w H (approach thermalNode X.1)) :
    Tendsto (rotateGrid ∘ w) H (approach thermalNode (rotateData X).1) :=
  tendsto_comap_iff.mpr ((tendsto_comap_iff.mp v).fst_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun d => period_at v (cyc d)))

lemma turn_value (X : Samples n) (k : ℤ) (P : Fin n → Label) (w : Mesh 1) :
    valueAt k (rotateData X) (backLabel ∘ P) (rotateGrid w) = valueAt k X P w :=
  rotate_local k P (rounded w X.2)

lemma Along.cycle (a : Along k j) : Along k (cyc j) := by
  intro n X h t P α H w o v z e
  refine (a n _ (rotate_separated h) t (backLabel ∘ P) (turning X v) (turning X z) ?_).congr
    (fun u => congrArg₂ (· - ·) (turn_value X k P (w u)) (turn_value X k P (o u)))
  exact fun u => ⟨(e u).1, fun i d => (e u).2 _ (cyc.injective.ne d)⟩

lemma along_each (a : SliceControl k) (j : Axis) : Along k j := by
  have b : Along k 2 := by
    intro n X h t P α H w o v z e
    exact length_control a h t P v z e
  fin_cases j
  · exact b.cycle
  · exact b.cycle.cycle
  · exact b

def exchangeGrid (w o : Mesh 1) (S : Finset Axis) : Mesh 1 :=
  {w with sides := fun j => if j ∈ S then o.sides j else w.sides j
          counts := fun j => by split; exact o.counts j; exact w.counts j}

lemma exchanged (v : Tendsto w H (approach thermalNode L)) (z : Tendsto o H (approach thermalNode L))
    (e : ∀ i, (w i).a = (o i).a) (S : Finset Axis) :
    Tendsto (fun i => exchangeGrid (w i) (o i) S) H (approach thermalNode L) := by
  refine tendsto_comap_iff.mpr ((tendsto_comap_iff.mp v).fst_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => ?_))
  by_cases h : j ∈ S
  · exact (period_at z j).congr fun i => by simp only [exchangeGrid,if_pos h,lengths,e i]
  exact (period_at v j).congr fun i => by simp only [exchangeGrid,if_neg h,lengths]


end YMCS.Marked.XJ.Match
end

/-! ## BoxControl -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


theorem same_spacing (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode X.1)) (e : ∀ i, (w i).a = (o i).a) :
    Tendsto (fun u => valueAt k X P (w u) - valueAt k X P (o u)) H (𝓝 0) := by
  let g := fun S i => exchangeGrid (w i) (o i) S
  have l (S : Finset Axis) :
      Tendsto (fun u => valueAt k X P (w u) - valueAt k X P (g S u)) H (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      apply along_each a 2 n X h t P v (exchanged v z e ∅)
      exact fun _ => ⟨rfl,fun j _ => by simp [exchangeGrid]⟩
    | @insert j S _ ih =>
      have d := along_each a j n X h t P (exchanged v z e S) (exchanged v z e (insert j S))
        (fun _ => ⟨rfl,fun i b => by simp [exchangeGrid,b]⟩)
      have b := ih.add d
      rw [zero_add] at b
      exact b.congr (fun _ => sub_add_sub_cancel _ _ _)
  have d := along_each a 2 n X h t P (exchanged v z e univ) z
    (fun u => ⟨e u,fun _ _ => by simp [exchangeGrid]⟩)
  have b := (l univ).add d
  rw [zero_add] at b
  exact b.congr (fun _ => sub_add_sub_cancel _ _ _)

theorem simultaneous (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) {x : Marks w n} {y : Marks o n}
    (v : x.Approaches H X) (z : y.Approaches H X) (e : ∀ i, (w i).a = (o i).a) :
    Tendsto (fun u => localRead k P (x.obs u) - localRead k P (y.obs u)) H (𝓝 0) := by
  have m := x.thermal v
  have q := y.thermal z
  have f := same_grid a h P v (Marks.model_limit h.1 m)
  have g := same_grid a h P (Marks.model_limit h.1 q) z
  have r := (f.add (same_spacing a h t P m q e)).add g
  rw [zero_add,zero_add] at r
  refine r.congr fun u => ?_
  change (localRead k P (x.obs u) - valueAt k X P (w u) + _) +
    (valueAt k X P (o u) - localRead k P (y.obs u)) = _
  rw [sub_add_sub_cancel,sub_add_sub_cancel]


end YMCS.Marked.XJ.Match
end

/-! ## Canonical -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
variable {o : α → Mesh 1}


def barCount (a L : ℝ) : ℕ+ :=
  ⟨max 2 ⌊L/a⌋₊, lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)⟩

def boxed (L : Period) (w : Mesh 1) : Mesh 1 :=
  {w with sides := fun j => barCount w.a (L j)
          counts := fun _ => le_max_left _ _}

lemma bar_approx {r : ℝ} (a : 0 < β) (p : 0 < r) :
    |β * (barCount β r).val - r| ≤ 2*β := by
  have b := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (r/β)) a
  have c := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg p.le a.le)) a.le
  rw [mul_div_cancel₀ _ a.ne'] at b c
  rw [abs_le]
  constructor
  · have h : (⌊r/β⌋₊:ℝ) ≤ (barCount β r).val := by exact_mod_cast le_max_right _ _
    linarith only [b,mul_le_mul_of_nonneg_left h a.le,a]
  change β * (max 2 ⌊r/β⌋₊ : ℕ) - r ≤ 2*β
  rcases max_choice 2 ⌊r/β⌋₊ with x|x <;> rw [x] <;> push_cast <;> linarith

lemma box_limit (h : L ∈ sizes) {A : α → Period} (v : Tendsto A H (𝓝 L))
    (a : Tendsto (fun i => (w i).a) H (𝓝 0)) :
    Tendsto (fun i => boxed (A i) (w i)) H (approach thermalNode L) := by
  refine tendsto_comap_iff.mpr (a.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  have b := tendsto_pi_nhds.mp v j
  have c := a.const_mul 2
  rw [mul_zero] at c
  have d : Tendsto (fun i => (w i).a * (barCount (w i).a (A i j)).val - A i j) H (𝓝 0) := by
    refine squeeze_zero_norm' ?_ c
    filter_upwards [b.eventually (lt_mem_nhds (h j))] with i q
    rw [Real.norm_eq_abs]
    exact bar_approx (w i).pos q
  have f := d.add b
  simp only [sub_add_cancel,zero_add] at f
  exact f

def referenceSeed : Mesh 1 := ⟨1/2,by norm_num,fun _ => 2,fun _ => by decide,
  2,by decide,by norm_num⟩

def meshFor (a : ℝ) : Mesh 1 :=
  if h : 0 < a ∧ a ≤ referenceSeed.a then
    let r := MarkFlow.nearest_ref referenceSeed h.1 h.2
    ⟨a,h.1,referenceSeed.sides,referenceSeed.counts,r.choose,r.choose_spec.1,r.choose_spec.2⟩
  else referenceSeed

lemma seed_spacing : ∀ᶠ a in 𝓝[>] (0:ℝ), (meshFor a).a = a := by
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [v.eventually (gt_mem_nhds referenceSeed.pos),
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a p q
  simp only [meshFor,dif_pos (show 0 < a ∧ a ≤ referenceSeed.a from ⟨q,p.le⟩)]

def referenceBox (L : Period) (a : ℝ) := boxed L (meshFor a)

lemma reference_limit (h : L ∈ sizes) :
    Tendsto (referenceBox L) (𝓝[>] (0:ℝ)) (approach thermalNode L) := by
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  exact box_limit (w:=meshFor) h tendsto_const_nhds (v.congr' (seed_spacing.mono fun _ g => g.symm))


end YMCS.Marked.XJ.Match
end

/-! ## SampleBoxes -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def preset (k : ℤ) (P : Fin n → Label) (L : Period) (A : Locations n) (a : ℝ) :=
  localRead k P (rounded (referenceBox L a) A)

lemma spacing_right (L : Period) :
    Tendsto (fun w : Mesh 1 => w.a) (approach thermalNode L) (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨spacing L,Eventually.of_forall fun u => u.pos⟩

lemma box_agree (w : Mesh 1) (q : (meshFor w.a).a = w.a)
    (k : ℤ) (P : Fin n → Label) (L : Period) (A : Locations n) :
    preset k P L A w.a = localRead k P (rounded (boxed L w) A) := by
  exact congrArg (fun a => prodMean (N:=fun j => barCount a (L j)) (beta 1 a) k fun i =>
    localQ a (beta 1 a) k (P i) (fun j => snap (barCount a (L j)) (A i j))) q

lemma nearby_boxes (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n) (P : Fin n → Label) :
    Tendsto (fun v : Period × Mesh 1 =>
      localRead k P (rounded v.2 X.2) - preset k P v.1 X.2 v.2.a)
      ((𝓝 X.1) ×ˢ approach thermalNode X.1) (𝓝 0) := by
  let H := (𝓝 X.1) ×ˢ approach (thermalNode (R:=1)) X.1
  let w : Period × Mesh 1 → Mesh 1 := Prod.snd
  have v : Tendsto w H (approach thermalNode X.1) := tendsto_snd
  have b := box_limit (w:=w) h.1 (A:=Prod.fst) (H:=H) tendsto_fst ((spacing X.1).comp v)
  refine (same_spacing a h t P v b (fun _ => rfl)).congr' ?_
  filter_upwards [((spacing_right X.1).comp v).eventually seed_spacing] with u e
  rw [box_agree u.2 e]
  rfl

lemma dense_boxes (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n) (P : Fin n → Label)
    (d : ∃ᶠ L in 𝓝 X.1, ∃ z, Tendsto (preset k P L X.2) (𝓝[>] (0:ℝ)) (𝓝 z)) :
    FixedLocations k X.1 P X.2 := by
  letI := thermal_samples (R:=1) one_pos X.1 h.1
  refine complete_limit (H:=approach thermalNode X.1) (F:=fun w => localRead k P (rounded w X.2))
    (y:=X.1) (G:=fun L w => preset k P L X.2 w.a) (nearby_boxes a h t P) ?_
  exact d.mono fun _ ⟨z,b⟩ => ⟨z,b.comp (spacing_right X.1)⟩

def BoxList (B : Set Period) := B.Countable ∧ ∀ L ∈ sizes, ∃ᶠ M in 𝓝 L, M ∈ B ∧ M ∈ sizes

theorem boxes_exist : ∃ B, BoxList B := by
  obtain ⟨B,b,d⟩ := TopologicalSpace.exists_countable_dense Period
  refine ⟨B,b,fun L h => ?_⟩
  refine (mem_closure_iff_frequently.mp (d L)).and_eventually ?_
  change ∀ᶠ M in 𝓝 L, ∀ i : Axis, 0 < M i
  rw [eventually_all]
  exact fun j => (continuous_apply j).continuousAt.eventually (lt_mem_nhds (h j))


end YMCS.Marked.XJ.Match
end

/-! ## Countable -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {D : ∀ n, Set (Locations n)} {F : Prescription}

def PresetLimits (k : ℤ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (preset k P L A) (𝓝[>] (0:ℝ)) (𝓝 z)

theorem reduce_boxes (a : OneMove k) (b : BoxList B) (d : SampleLists D) :
    DiscreteLimits k D ↔ PresetLimits k B D := by
  constructor
  · intro u n t P L _ h A g
    obtain ⟨z,v⟩ := u n t P L h A g
    exact ⟨z,v.comp (reference_limit h)⟩
  intro u n t P L h A g
  refine dense_boxes ((one_move_iff _).mpr a) (strict_clear h ((d n).1 g)) (by omega) P ?_
  exact (b.2 L h).mono fun M e => u n t P M e.1 e.2 A g

/-- Only a countable family of scalar limits is needed besides one-slice
bounds and continuity. Each scalar test still uses all real spacings approaching zero. -/
theorem countable_target (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ PresetLimits k.natAbs B D := by
  rw [reduced_target k u v d]
  exact and_congr_right fun a => reduce_boxes a b d

def PresetCurrents (k : ℤ) (F : Prescription) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (fun t => roundedCurrent k F P A (referenceBox L t)) (𝓝[>] (0:ℝ)) (𝓝 z)

theorem countable_currents (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) (r : Tracks k.natAbs F) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ PresetCurrents k.natAbs F B D := by
  rw [countable_target k u v b d]
  refine and_congr_right fun a => ?_
  unfold PresetLimits PresetCurrents
  refine forall_congr' fun n => forall_congr' fun t => forall_congr' fun P =>
    forall_congr' fun L => forall_congr' fun _ => forall_congr' fun h =>
      forall_congr' fun A => forall_congr' fun f => ?_
  exact (exchange_limit (A:=fun x => roundedCurrent k.natAbs F P A (referenceBox L x))
    (B:=preset k.natAbs P L A)
    ((round_matching a r t P h ((d n).1 f)).comp (reference_limit h))).symm


end YMCS.Marked.XJ.Match
end

/-! ## Recover -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {δ : ℝ} {z : ℂ}

def midApproach (δ : ℝ) (X : Samples n) :=
  netFilter (IsMidpoint δ) (approach fieldNode X) Observation.grid

theorem recover_mid (h : X.1 ∈ sizes) (p : 0 < δ)
    (t : Tendsto (localRead k P) (midApproach δ X) (𝓝 z)) :
    Tendsto (localRead k P) (approach fieldNode X) (𝓝 z) := by
  have b : NetLimit (IsMidpoint δ) (approach fieldNode X) Observation.grid (wordCurve k P) z := by
    intro ε u
    filter_upwards [all_obs (net_bound t u)] with x g y e m
    have f := g y e m
    rw [curve_read,show (replaceGrid x y e).grid = regrid x.grid y e from rfl,re_beta] at f
    exact f
  exact (net_recovery (word_hot k P h) (grid_tends X) (midpoint_net δ) p b).congr
    (fun o => (curve_read k P o).symm)

def midCount (δ : ℝ) (M : ℕ) : ℕ := ⌈(M:ℝ)^2 * (M:ℝ)^δ⌉₊

def midSpacing (δ : ℝ) (M j : ℕ) :=
  4 / (4 * (M:ℝ) - 2 + ((j:ℝ)+1/2)/midCount δ M)

def schedule (δ : ℝ) := (𝓝[>] (0:ℝ)) ⊓
  𝓟 {a | ∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, a = midSpacing δ M j}

lemma scheduled (δ : ℝ) (X : Samples n) :
    Tendsto (fun o => o.grid.a) (midApproach δ X) (schedule δ) := by
  refine tendsto_inf.mpr ⟨((spacing_right X.1).comp (grid_tends X)).mono_left
    (net_le _ _ _),tendsto_principal.mpr ?_⟩
  rw [midApproach,netFilter,eventually_inf_principal]
  refine Eventually.of_forall fun o m => ?_
  obtain ⟨j,t,h⟩ := m
  refine ⟨o.grid.ref.val,o.grid.ref_count,j,t,?_⟩
  change o.grid.a = 4 / midBeta δ o.grid j
  rw [← h,beta,mul_one,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)]


end YMCS.Marked.XJ.Match
end

/-! ## MidMotion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


lemma sample_motion (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n) (P : Fin n → Label)
    (δ : ℝ) :
    Tendsto (fun v : Period × Observation 1 n =>
      localRead k P v.2 - preset k P v.1 X.2 v.2.grid.a)
      ((𝓝 X.1) ×ˢ midApproach δ X) (𝓝 0) := by
  let H := (𝓝 X.1) ×ˢ midApproach δ X
  let w := fun v : Period × Observation 1 n => v.2.grid
  let x : Marks w n := ⟨fun v => v.2.node,fun v => v.2.turns⟩
  have v : x.Approaches H X := by
    change Tendsto (Prod.snd : Period × Observation 1 n → _) H _
    exact tendsto_snd.mono_right (net_le _ _ _)
  have u := x.thermal v
  have b := same_grid a h P v (Marks.model_limit h.1 u)
  have g := (nearby_boxes a h t P).comp ((tendsto_fst (f:=𝓝 X.1)).prodMk u)
  have r := b.add g
  rw [zero_add] at r
  refine r.congr fun i => ?_
  exact sub_add_sub_cancel _ (localRead k P (rounded i.2.grid X.2)) _

theorem discrete_enough {δ : ℝ} (p : 0 < δ) (a : SliceControl k) (h : X ∈ separated n)
    (t : 0 < n) (P : Fin n → Label)
    (d : ∃ᶠ L in 𝓝 X.1, ∃ z, Tendsto (preset k P L X.2) (schedule δ) (𝓝 z)) :
    ∃ z, Tendsto (localRead k P) (approach fieldNode X) (𝓝 z) := by
  suffices b : ∃ z, Tendsto (localRead k P) (midApproach δ X) (𝓝 z) from
    b.imp fun _ f => recover_mid h.1 p f
  by_cases l : (midApproach δ X).NeBot
  · refine complete_limit (H:=midApproach δ X) (F:=localRead k P)
      (y:=X.1) (G:=fun L o => preset k P L X.2 o.grid.a) (sample_motion a h t P δ) ?_
    exact d.mono fun _ ⟨z,b⟩ => ⟨z,b.comp (scheduled δ X)⟩
  rw [not_neBot.mp l]
  exact ⟨0,tendsto_bot⟩


end YMCS.Marked.XJ.Match
end

/-! ## Enumerable -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {D : ∀ n, Set (Locations n)} {F : Prescription} {δ : ℝ}

def ScheduledLimits (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (preset k P L A) (schedule δ) (𝓝 z)

def ScheduledCurrents (k : ℤ) (δ : ℝ) (F : Prescription) (B : Set Period)
    (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (fun t => roundedCurrent k F P A (referenceBox L t)) (schedule δ) (𝓝 z)

/-- The schedule is common to all box sizes, locations and orders. It contains
4 ceil(M^(2+δ)) inverse couplings in the M-th reference cell, for any fixed δ > 0. -/
theorem scheduled_target (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ ScheduledLimits k.natAbs δ B D := by
  constructor
  · intro h
    obtain ⟨c,t⟩ := (countable_target k u v b d).mp h
    refine ⟨c,?_⟩
    intro n q P L y l A f
    exact (t n q P L y l A f).imp fun _ g => g.mono_left inf_le_left
  rintro ⟨c,t⟩
  refine (reduced_target k u v d).mpr ⟨c,?_⟩
  intro n q P L l A f
  obtain ⟨z,y⟩ := discrete_enough p ((one_move_iff _).mpr c) (strict_clear l ((d n).1 f))
    (by omega) P ((b.2 L l).mono fun M e => t n q P M e.1 e.2 A f)
  exact ⟨z,y.comp (round_limit (w:=id) (X:=(L,A)) (A:=fun _ => A) l tendsto_id
    tendsto_const_nhds)⟩

theorem scheduled_currents (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) (r : Tracks k.natAbs F) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ ScheduledCurrents k.natAbs δ F B D := by
  rw [scheduled_target k u v b d p]
  refine and_congr_right fun a => ?_
  unfold ScheduledLimits ScheduledCurrents
  refine forall_congr' fun n => forall_congr' fun t => forall_congr' fun P =>
    forall_congr' fun L => forall_congr' fun _ => forall_congr' fun h =>
      forall_congr' fun A => forall_congr' fun f => ?_
  exact (exchange_limit (A:=fun x => roundedCurrent k.natAbs F P A (referenceBox L x))
    (B:=preset k.natAbs P L A)
    (((round_matching a r t P h ((d n).1 f)).comp (reference_limit h)).mono_left inf_le_left)).symm


end YMCS.Marked.XJ.Match
end

/-! ## LocalCap -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


lemma Capped.sum {f : ι → α → ℂ} (S : Finset ι) (a : ∀ j, Capped H (f j)) :
    Capped H (fun i => ∑ j ∈ S, f j i) := by
  choose C g using show ∀ j, ∃ M : ℝ, ∀ᶠ u in H, ‖f j u‖ ≤ M from a
  have z : ∀ᶠ u in H, ∀ i ∈ S, ‖f i u‖ ≤ C i := by
    rw [eventually_all_finset]
    exact fun i _ => g i
  refine ⟨∑ i ∈ S, C i,?_⟩
  filter_upwards [z] with u y
  exact (norm_sum_le _ _).trans (sum_le_sum y)

lemma canonical_bound (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) (v : Tendsto w H (approach thermalNode X.1)) :
    Capped H (fun i => valueAt k X P (w i)) := by
  obtain ⟨ρ,p,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  have l : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,t⟩⟩
  let x := Marks.model w X
  let F := fun (T : Finset (Fin n)) (u : α) =>
    (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) * borrowed k ρ P T x u
  have m : SameSpace w w := fun _ => ⟨rfl,fun _ _ => rfl⟩
  have g (T : Finset (Fin n)) : Capped H (F T) :=
    ((Parallel.prod (univ \ T) (fun i => renorm_parallel a h p s P i v v m)).mul
      (borrowed_parallel a h p s l P T v v m)).1
  have z : (fun i => valueAt k X P (w i)) =
      fun i => ∑ T ∈ (univ : Finset (Fin n)).powerset, F T i :=
    funext fun i => exact_recenter k ρ P x i
  rw [z]
  exact Capped.sum _ g

lemma compact_sequence [Countable ι] (F : ι → ℕ → ℂ)
    (b : ∀ i, Capped atTop (F i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ z, Tendsto (F i ∘ φ) atTop (𝓝 z) := by
  have m (i : ι) : ∃ M : ℝ, ∀ j, ‖F i j‖ ≤ M := by
    obtain ⟨M,g⟩ := b i
    obtain ⟨N,p⟩ := eventually_atTop.1 g
    refine ⟨max M (∑ j ∈ range N, ‖F i j‖),fun j => ?_⟩
    rcases lt_or_ge j N with t|t
    · exact le_max_of_le_right (single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr t))
    exact le_max_of_le_left (p j t)
  choose M g using m
  have l := isCompact_univ_pi (fun i => isCompact_closedBall (0:ℂ) (M i))
  obtain ⟨z,_,φ,p,t⟩ := l.tendsto_subseq (x:=fun j i => F i j)
    (fun j i _ => by rw [Metric.mem_closedBall,dist_zero_right]; exact g i j)
  exact ⟨φ,p,fun i => ⟨z i,tendsto_pi_nhds.mp t i⟩⟩


end YMCS.Marked.XJ.Match
end

/-! ## Selection -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {B : Set Period} {D : ∀ n, Set (Locations n)} {s : ℕ → Mesh 1}

def Tests (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  Σ n : ℕ, (Fin n → Label) × B × D n

def trialBox (k : ℤ) (P : Fin n → Label) (X : Samples n) (w : Mesh 1) :=
  valueAt k X P (boxed X.1 w)

theorem extract_dense (a : SliceControl k) (b : BoxList B) (d : SampleLists D)
    (v : Tendsto (fun i => (s i).a) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, 2 ≤ n → ∀ P : Fin n → Label,
      ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
      ∃ z, Tendsto (fun i => trialBox k P (L,A) (s (φ i))) atTop (𝓝 z) := by
  letI : Countable B := b.1.to_subtype
  letI : ∀ m, Countable (D m) := fun m => (d m).2.1.to_subtype
  letI : Countable (Tests B D) := by unfold Tests;infer_instance
  let f : Tests B D → ℕ → ℂ := fun ⟨m,P,L,A⟩ =>
    if 2 ≤ m ∧ L.val ∈ sizes then fun i => trialBox k P (L.val,A.val) (s i) else fun _ => 0
  have h (x : Tests B D) : Capped atTop (f x) := by
    obtain ⟨m,P,L,A⟩ := x
    by_cases g : 2 ≤ m ∧ L.val ∈ sizes
    · simp only [f,if_pos g]
      exact canonical_bound a (strict_clear g.2 ((d m).1 A.property)) (by omega) P
        (box_limit (w:=s) g.2 tendsto_const_nhds v)
    simp only [f,if_neg g]
    exact ⟨0,Eventually.of_forall fun _ => (norm_zero).le⟩
  obtain ⟨φ,u,r⟩ := compact_sequence f h
  refine ⟨φ,u,?_⟩
  intro n y P L e z A q
  simpa only [f,if_pos (And.intro y z),Function.comp_def] using
    r ⟨n,P,⟨L,e⟩,⟨A,q⟩⟩

def following (s : ℕ → Mesh 1) (X : Samples n) : Filter (ℕ × Observation 1 n) :=
  (atTop ×ˢ approach fieldNode X) ⊓ 𝓟 {v | (s v.1).a = v.2.grid.a}

lemma following_id (s : ℕ → Mesh 1) (X : Samples n) :
    Tendsto Prod.fst (following s X) atTop :=
  tendsto_fst.mono_left inf_le_left

lemma following_obs (s : ℕ → Mesh 1) (X : Samples n) :
    Tendsto Prod.snd (following s X) (approach fieldNode X) :=
  tendsto_snd.mono_left inf_le_left

lemma following_nonempty (h : X.1 ∈ sizes) (v : Tendsto (fun i => (s i).a) atTop (𝓝 0)) :
    (following s X).NeBot := by
  let y := fun i => rounded (boxed X.1 (s i)) X.2
  have f : Tendsto y atTop (approach fieldNode X) :=
    round_limit (X:=X) (A:=fun _ => X.2) h
      (box_limit (w:=s) h tendsto_const_nhds v) tendsto_const_nhds
  have b : Tendsto (fun i => (i,y i)) atTop (following s X) :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk f,tendsto_principal.mpr
      (Eventually.of_forall fun _ => rfl)⟩
  exact b.neBot


end YMCS.Marked.XJ.Match
end

/-! ## SelectedMotion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {B : Set Period} {D : ∀ n, Set (Locations n)} {s : ℕ → Mesh 1}

lemma trial_exact (k : ℤ) (P : Fin n → Label) (X : Samples n) {w o : Mesh 1} (p : w.a = o.a) :
    trialBox k P X w = trialBox k P X o :=
  congrArg (fun a => prodMean (N:=fun j => barCount a (X.1 j)) (beta 1 a) k fun i =>
    localQ a (beta 1 a) k (P i) (fun j => snap (barCount a (X.1 j)) (X.2 i j))) p

lemma selected_motion (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) (s : ℕ → Mesh 1) :
    Tendsto (fun v : Samples n × ℕ × Observation 1 n =>
      localRead k P v.2.2 - trialBox k P v.1 (s v.2.1))
      ((𝓝 X) ×ˢ following s X) (𝓝 0) := by
  let H := (𝓝 X) ×ˢ following s X
  let w := fun v : Samples n × ℕ × Observation 1 n => v.2.2.grid
  let x : Marks w n := ⟨fun v => v.2.2.node,fun v => v.2.2.turns⟩
  have e : x.Approaches H X := (following_obs s X).comp tendsto_snd
  have f : Tendsto Prod.fst H (𝓝 X) := tendsto_fst
  let o := fun v : Samples n × ℕ × Observation 1 n => boxed v.1.1 (w v)
  let y : Marks o n :=
    ⟨fun v => (rounded (o v) v.1.2).node,fun v => (rounded (o v) v.1.2).turns⟩
  have l : y.Approaches H X :=
    round_limit (A:=fun v => v.1.2) h.1 (box_limit (w:=w) h.1 f.fst_nhds
      ((spacing X.1).comp (x.thermal e))) f.snd_nhds
  have g : ∀ᶠ v in following s X, (s v.1).a = v.2.grid.a := by
    rw [following,eventually_inf_principal]
    exact Eventually.of_forall fun _ b => b
  refine (simultaneous a h t P e l (fun _ => rfl)).congr' ?_
  filter_upwards [tendsto_snd.eventually g] with v q
  exact congrArg (localRead k P v.2.2 - ·) (trial_exact k P v.1 q.symm)

lemma often_tests (b : BoxList B) (d : SampleLists D) (h : X.1 ∈ sizes) :
    ∃ᶠ Y in 𝓝 X, Y.1 ∈ B ∧ Y.1 ∈ sizes ∧ Y.2 ∈ D n := by
  have f : ∃ᶠ A in 𝓝 X.2, A ∈ D n :=
    mem_closure_iff_frequently.mp ((d n).2.2 X.2)
  rw [← show (X.1,X.2) = X from rfl,nhds_prod_eq]
  intro c
  obtain ⟨_,u,_,v,t⟩ := eventually_prod_iff.mp c
  obtain ⟨M,⟨z,x⟩,e⟩ := ((b.2 X.1 h).and_eventually u).exists
  obtain ⟨A,y,r⟩ := (f.and_eventually v).exists
  exact t e r ⟨z,x,y⟩


end YMCS.Marked.XJ.Match
end

/-! ## Compact -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s : ℕ → Mesh 1}

def ConvergesAlong (k : ℤ) (s : ℕ → Mesh 1) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (fun v => localRead k P v.2) (following s X) (𝓝 z)

def Precompact (k : ℤ) :=
  ∀ s : ℕ → Mesh 1, Tendsto (fun i => (s i).a) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesAlong k (s ∘ φ)

/-- One shared subsequence, valid simultaneously for all orders, label choices,
boxes and separated configurations. The mesh in each observation only has
to agree with the selected spacing. Its sides and lifts can vary. -/
theorem common_subsequence (a : OneMove k) : Precompact k := by
  intro s v
  obtain ⟨B,b⟩ := boxes_exist
  obtain ⟨D,d⟩ := sample_lists_exist
  have c : SliceControl k := (one_move_iff _).mpr a
  obtain ⟨φ,p,f⟩ := extract_dense c b d v
  refine ⟨φ,p,?_⟩
  intro n t P X h
  haveI := following_nonempty (X:=X) (s:=s ∘ φ) h.1 (v.comp p.tendsto_atTop)
  refine complete_limit (H:=following (s ∘ φ) X) (F:=fun v => localRead k P v.2)
    (G:=fun Y v => trialBox k P Y ((s ∘ φ) v.1)) (y:=X)
    (selected_motion c h (by omega) P _) ?_
  refine (often_tests b d h.1).mono ?_
  intro Y q
  obtain ⟨z,g⟩ := f n t P Y.1 q.1 q.2.1 Y.2 q.2.2
  exact ⟨z,g.comp (following_id _ _)⟩

lemma ConvergesAlong.read (a : ConvergesAlong k s) (h : X ∈ separated n)
    (t : 2 ≤ n) (P : Fin n → Label) :
    ∃ z, ∀ o : ℕ → Observation 1 n, Tendsto o atTop (approach fieldNode X) →
      (∀ i, (s i).a = (o i).grid.a) → Tendsto (localRead k P ∘ o) atTop (𝓝 z) := by
  obtain ⟨z,f⟩ := a n t P X h
  refine ⟨z,fun o q e => ?_⟩
  have b : Tendsto (fun i => (i,o i)) atTop (following s X) :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk q,tendsto_principal.mpr (Eventually.of_forall e)⟩
  have l := f.comp b
  simp only [Function.comp_def] at l ⊢
  exact l


end YMCS.Marked.XJ.Match
end

/-! ## SubGram -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s : ℕ → Mesh 1} {x y : Marks s n}

lemma ConvergesAlong.all (a : ConvergesAlong k s) (h : X ∈ separated n) (P : Fin n → Label) :
    ∃ z, ∀ o : ℕ → Observation 1 n, Tendsto o atTop (approach fieldNode X) →
      (∀ i, (s i).a = (o i).grid.a) → Tendsto (localRead k P ∘ o) atTop (𝓝 z) := by
  rcases n with _|(_|n)
  · exact ⟨1,fun o _ _ => tendsto_const_nhds.congr fun i => (local_empty k P (o i)).symm⟩
  · exact ⟨0,fun o _ _ => tendsto_const_nhds.congr fun i => (local_one k P (o i)).symm⟩
  exact a.read h (by omega) P

lemma selected_gram (a : ConvergesAlong k s) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (b : Slice X S) :
    ∃ z : ℂ, ∀ x y : Marks s n, x.Approaches atTop X → y.Approaches atTop X →
      Tendsto (gram k h.1 p P S x y) atTop (𝓝 z) := by
  let e := (Fintype.equivFin (Bool × S)).symm
  obtain ⟨z,t⟩ := a.all (doubled_clear (shorter_pos h.1 p) (projected h b) e)
    (fun i => P (e i).2.val)
  refine ⟨(∏ i ∈ S, parity 2 (P i))*z,fun x y l v => ?_⟩
  refine ((t _ (joined_limit h.1 p e l v) (fun _ => rfl)).const_mul _).congr fun u => ?_
  exact (congrArg (_ * ·) (cross_eq k h.1 p P x y e u)).trans (gram_formula ..).symm

lemma subnorm (a : ConvergesAlong k s) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (b : Slice X S) (l : x.Approaches atTop X) (v : y.Approaches atTop X) :
    (∃ z : ℝ, Tendsto (fun u => normRP (beta 1 (s u).a) k
      (sliceValue k h.1 p P S x false u)) atTop (𝓝 z)) ∧
    Tendsto (changeNorm k h.1 p P S x y) atTop (𝓝 0) := by
  obtain ⟨z,o⟩ := selected_gram a h p P b
  have t : Continuous (fun c : ℂ => Real.sqrt c.re) :=
    Real.continuous_sqrt.comp Complex.continuous_re
  refine ⟨⟨_,(t.tendsto z).comp (o _ _ l l)⟩,?_⟩
  have g := (t.tendsto _).comp
    (((o _ _ l l).sub (o _ _ l v)).sub ((o _ _ v l).sub (o _ _ v v)))
  simp only [sub_self,Complex.zero_re,Real.sqrt_zero] at g
  exact g.congr fun u => (four_grams _ _ (slice_cont ..) (slice_cont ..)).symm


end YMCS.Marked.XJ.Match
end

/-! ## SeqTest -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


def Subtest (H : Filter α) (f g : α → ℝ) : Prop :=
  ∀ u : ℕ → α, Tendsto u atTop H → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∃ z : ℝ, Tendsto (f ∘ (u ∘ φ)) atTop (𝓝 z)) ∧ Tendsto (g ∘ (u ∘ φ)) atTop (𝓝 0)

lemma Subtest.force [H.IsCountablyGenerated] {f g : α → ℝ} (a : Subtest H f g) :
    (∃ B, ∀ᶠ u in H, f u ≤ B) ∧ Tendsto g H (𝓝 0) := by
  constructor
  · by_contra q
    have b : ∃ᶠ v in (atTop : Filter ℝ) ×ˢ H, ¬ f v.2 ≤ v.1 := by
      intro y
      have e : ∀ᶠ v in (atTop : Filter ℝ) ×ˢ H, f v.2 ≤ v.1 :=
        y.mono fun _ i => not_not.mp i
      obtain ⟨_,p,_,w,h⟩ := eventually_prod_iff.mp e
      obtain ⟨z,d⟩ := p.exists
      exact q ⟨z,w.mono fun _ r => h d r⟩
    obtain ⟨u,l,t⟩ := exists_seq_forall_of_frequently b
    obtain ⟨φ,m,⟨z,e⟩,_⟩ := a _ (tendsto_snd.comp l)
    have d := (tendsto_fst.comp l).comp m.tendsto_atTop
    obtain ⟨i,r,v⟩ := ((e.eventually (gt_mem_nhds (lt_add_one _))).and
      (d.eventually (eventually_ge_atTop (z+1)))).exists
    exact t (φ i) (r.le.trans v)
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  by_contra q
  have b : ∃ᶠ v in H, ¬ dist (g v) 0 < ε := by
    intro y
    exact q (y.mono fun _ i => not_not.mp i)
  obtain ⟨u,l,t⟩ := exists_seq_forall_of_frequently b
  obtain ⟨φ,_,_,e⟩ := a _ l
  obtain ⟨i,r⟩ := (Metric.tendsto_nhds.mp e ε p).exists
  exact t (φ i) r

def Marks.restrict (x : Marks w n) (u : ℕ → α) : Marks (w ∘ u) n :=
  ⟨fun i => x.loc (u i),x.wind ∘ u⟩

local instance approach_countable {Y : Type} [MetricSpace Y] (f : α → ℝ × Y) (x : Y) :
    (approach f x).IsCountablyGenerated := by unfold approach;infer_instance



lemma precompact_control (a : Precompact k) : SliceControl k := by
  intro n X h ρ p P S b α H w x y t v
  let G := comap x.obs (approach fieldNode X) ⊓ comap y.obs (approach fieldNode X)
  have c : H ≤ G := le_inf (tendsto_iff_comap.mp t) (tendsto_iff_comap.mp v)
  let f := fun i => normRP (beta 1 (w i).a) k (sliceValue k h.1 p P S x false i)
  have r : Subtest G f (changeNorm k h.1 p P S x y) := by
    intro u z
    have l : (x.restrict u).Approaches atTop X :=
      (tendsto_comap.mono_left (show G ≤ comap x.obs _ from inf_le_left)).comp z
    have m : (y.restrict u).Approaches atTop X :=
      (tendsto_comap.mono_left (show G ≤ comap y.obs _ from inf_le_right)).comp z
    obtain ⟨φ,d,j⟩ := a (w ∘ u) ((spacing X.1).comp ((x.restrict u).thermal l))
    have e : (x.restrict (u ∘ φ)).Approaches atTop X := Tendsto.comp l d.tendsto_atTop
    have g : (y.restrict (u ∘ φ)).Approaches atTop X := Tendsto.comp m d.tendsto_atTop
    obtain ⟨⟨z₀,z₁⟩,z₂⟩ := subnorm (x:=x.restrict (u ∘ φ)) (y:=y.restrict (u ∘ φ)) j h p P b e g
    refine ⟨φ,d,⟨z₀,z₁.congr (fun _ => ?_)⟩,z₂.congr (fun _ => ?_)⟩
    · rfl
    · rfl
  obtain ⟨⟨B,z⟩,l⟩ := r.force
  exact ⟨⟨B,z.filter_mono c⟩,l.mono_left c⟩

theorem precompact_iff (k : ℤ) : Precompact k ↔ OneMove k :=
  ⟨fun a => single_required (precompact_control a),fun a => common_subsequence a⟩


end YMCS.Marked.XJ.Match
end

/-! ## PairBound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LengthChange
variable {l : ℕ}

theorem moving_bound (a : SliceControl k) (h : X ∈ separated n) (t : 0 < n)
    (P : Fin n → Label) :
    Capped (approach fieldNode X) (localRead k P) := by
  let w : Observation 1 n → Mesh 1 := Observation.grid
  let x : Marks w n := ⟨fun v => v.node,fun v => v.turns⟩
  have v : x.Approaches (approach fieldNode X) X := tendsto_id
  have b := same_grid a h P v (Marks.model_limit h.1 (x.thermal v))
  have y : Tendsto (fun u => valueAt k X P (w u) - localRead k P u)
      (approach fieldNode X) (𝓝 0) := by
    have l := b.neg
    rw [neg_zero] at l
    exact l.congr (fun _ => neg_sub _ _)
  exact Parallel.right (f:=fun u => valueAt k X P (w u))
    ⟨canonical_bound a h t P (x.thermal v),y⟩

theorem physical_pair_bound (a : SliceControl l) : PairBound l := by
  intro L hL q
  obtain ⟨C,t⟩ := moving_bound a (pair_separated hL) (by decide) (fun _ => q)
  refine ⟨|C|+1,by positivity,?_⟩
  have hs := eventually_comap.mp t
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp hs
  have u : Tendsto (thermalNode (R:=1)) (base L) (𝓝 (0,L)) := tendsto_comap
  filter_upwards [u.eventually (Metric.ball_mem_nhds _ d),
    fine_mesh hL (show 0 < min (δ/4) (1/100) by positivity)] with Q e o
  intro r f
  obtain ⟨x,v,g,m⟩ := close_pair d Q f e o
  refine ⟨x,g,(pair_norm Q x v l q).trans ?_⟩
  exact ((b (Metric.mem_ball.mpr m)) (samplePair Q x v) rfl).trans
    ((le_abs_self _).trans (lt_add_one _).le)


end YMCS.Marked.XJ.Match
end

/-! ## MeanAlong -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LengthChange
variable {l : ℕ} {s : ℕ → Mesh 1} {W : Period → ℝ}

def alongScale (s : ℕ → Mesh 1) (L : Period) :=
  base L ⊓ comap Mesh.a (map (fun i => (s i).a) atTop)

def DiagonalAlong (l : ℕ) (s : ℕ → Mesh 1) (i : Axis) :=
  ∀ L ∈ sizes, ∃ z, Tendsto (oneDiag l i) (alongScale s L) (𝓝 z)

lemma DiagonalAlong.next (a : DiagonalAlong l s i) : DiagonalAlong l s (cyc i) := by
  intro L h
  obtain ⟨z,q⟩ := a (L ∘ cyc) (fun j => h (cyc j))
  have v : Tendsto (permuteMesh (R:=1)) (base L) (base (L ∘ cyc)) := by
    have t : Tendsto (thermalNode (R:=1)) (base L) (𝓝 (0,L)) := tendsto_comap
    exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp t.snd_nhds (cyc j)))
  have g : Tendsto permuteMesh (alongScale s L) (alongScale s (L ∘ cyc)) := by
    refine tendsto_inf.mpr ⟨v.mono_left inf_le_left,tendsto_comap_iff.mpr ?_⟩
    exact (tendsto_comap (f:=Mesh.a)).mono_left inf_le_right
  exact ⟨z,(q.comp g).congr (cycle_one l i)⟩

lemma all_along (a : solves l (map (fun i => (s i).a) atTop) W) (i : Axis) :
    DiagonalAlong l s i := by
  have x : DiagonalAlong l s 0 := fun _ h => ⟨_,(a _ h).ofReal.congr (first_real _)⟩
  have y := x.next
  rw [show cyc 0 = 1 by decide] at y
  have z := y.next
  rw [show cyc 1 = 2 by decide] at z
  fin_cases i
  · exact x
  · exact y
  · exact z

lemma follow_grid (s : ℕ → Mesh 1) (X : Samples n) :
    Tendsto (fun v => v.2.grid) (following s X) (alongScale s X.1) := by
  refine tendsto_inf.mpr ⟨(grid_tends X).comp (following_obs s X),tendsto_comap_iff.mpr ?_⟩
  have q : Tendsto (fun i => (s i).a) atTop (map (fun i => (s i).a) atTop) := tendsto_map
  have b := q.comp (following_id s X)
  refine b.congr' ?_
  rw [EventuallyEq,following,eventually_inf_principal]
  exact Eventually.of_forall fun _ g => g

lemma along_difference (a : solves l (map (fun i => (s i).a) atTop) W) (h : X ∈ separated n)
    (P : Fin n → Label) (j : Fin n) :
    ∃ z, Tendsto (fun v => -diffRead l P v.2 j) (following s X) (𝓝 z) := by
  by_cases e : (P j).val.1 = (P j).val.2
  · let i := (P j).val.1
    have r : P j = diag i := Subtype.ext (Prod.ext rfl e.symm)
    obtain ⟨z,q⟩ := all_along a i X.1 h.1
    refine ⟨-z,(q.comp (follow_grid s X)).neg.congr fun o => ?_⟩
    rw [diff_origin,r]
    rfl
  refine ⟨0,tendsto_const_nhds.congr fun o => ?_⟩
  rw [diffRead,Half.off_single _ _ _ _ _ _ e,neg_zero]


end YMCS.Marked.XJ.Match
end

/-! ## Restore -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LengthChange
variable {l : ℕ} {s : ℕ → Mesh 1} {W : Period → ℝ}

theorem ConvergesAlong.part (b : ConvergesAlong k s) (h : X ∈ separated n)
    (P : Fin n → Label) (e : Fin m ↪ Fin n) :
    ∃ z, Tendsto (fun v => localRead k (P ∘ e) (subObs v.2 e)) (following s X) (𝓝 z) := by
  rcases m with _|(_|m)
  · exact ⟨1,tendsto_const_nhds.congr fun v => (local_empty k (P ∘ e) (subObs v.2 e)).symm⟩
  · exact ⟨0,tendsto_const_nhds.congr fun v => (local_one k (P ∘ e) (subObs v.2 e)).symm⟩
  let Y : Samples (m+2) := (X.1,X.2 ∘ e)
  have t : Y ∈ separated _ := ⟨h.1,fun _ _ p => h.2 _ _ (e.injective.ne p)⟩
  obtain ⟨z,f⟩ := b _ (by omega) (P ∘ e) Y t
  have r : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  have u : Tendsto (fun o => subObs o e) (approach fieldNode X) (approach fieldNode Y) := by
    apply tendsto_comap_iff.mpr
    exact r.fst_nhds.prodMk_nhds (r.snd_nhds.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr
      fun j => tendsto_pi_nhds.mp r.snd_nhds.snd_nhds (e j)))
  have g : Tendsto (fun v => (v.1,subObs v.2 e)) (following s X) (following s Y) := by
    refine tendsto_inf.mpr ⟨(following_id s X).prodMk (u.comp (following_obs s X)),
      tendsto_principal.mpr ?_⟩
    rw [following,eventually_inf_principal]
    exact Eventually.of_forall fun _ i => i
  have l := f.comp g
  simp only [Function.comp_def] at l ⊢
  exact ⟨z,l⟩

theorem reference_along (a : solves l (map (fun i => (s i).a) atTop) W)
    (b : ConvergesAlong l s) (h : X ∈ separated n) (P : Fin n → Label) :
    ∃ z, Tendsto (fun v => Torus.reading 1 l P v.2) (following s X) (𝓝 z) := by
  choose A f using fun T : Finset (Fin n) => b.part h P (slots T)
  choose B g using along_difference a h P
  refine ⟨assemble 1 A B,(assemble_limit tendsto_const_nhds f g).congr fun v => ?_⟩
  exact (sub_reading l P v.2).symm

lemma scale_sub {φ : ℕ → ℕ} (t : StrictMono φ)
    (a : solves l (map (fun i => (s i).a) atTop) W) :
    solves l (map (fun i => ((s ∘ φ) i).a) atTop) W := by
  have e : map (fun i => ((s ∘ φ) i).a) atTop ≤ map (fun i => (s i).a) atTop :=
    (show Tendsto (fun i => (s i).a) atTop (map (fun i => (s i).a) atTop) from
      tendsto_map).comp t.tendsto_atTop
  exact fun L h => (a L h).mono_left (inf_le_inf le_rfl (comap_mono e))


end YMCS.Marked.XJ.Match
end

/-! ## Continuity -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s : ℕ → Mesh 1}

lemma stable_nhds {p : ℕ × Observation 1 n → Prop}
    (t : ∀ᶠ v in following s X, p v) :
    ∀ᶠ Y in 𝓝 X, ∀ᶠ v in following s Y, p v := by
  simp only [following,eventually_inf_principal] at t ⊢
  obtain ⟨A,b,B,d,e⟩ := eventually_prod_iff.mp t
  obtain ⟨ε,h,y⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp d)
  have g : Tendsto (fun Y => ((0:ℝ),Y)) (𝓝 X) (𝓝 (0,X)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [g.eventually (Metric.ball_mem_nhds _ h)] with Y q
  have m : Tendsto fieldNode (approach (fieldNode (R:=1)) Y) (𝓝 (0,Y)) := tendsto_comap
  refine eventually_prod_iff.mpr ⟨A,b,B,?_,e⟩
  filter_upwards [m.eventually (Metric.isOpen_ball.mem_nhds q)] with o l
  exact y l o rfl

def SelectedReturns (s : ℕ → Mesh 1) (f : Observation 1 n → ℂ) :=
  ∃ F : Samples n → ℂ, ContinuousOn F (separated n) ∧
    ∀ X ∈ separated n, (following s X).NeBot ∧
      Tendsto (fun v => f v.2) (following s X) (𝓝 (F X))

theorem selected_continuity (v : Tendsto (fun i => (s i).a) atTop (𝓝 0))
    {f : Observation 1 n → ℂ} (b : ∀ X ∈ separated n,
      ∃ z, Tendsto (fun v => f v.2) (following s X) (𝓝 z)) : SelectedReturns s f := by
  choose! F g using b
  refine ⟨F,?_,fun X h => ⟨following_nonempty h.1 v,g X h⟩⟩
  rw [Metric.continuousOn_iff']
  intro X h ε e
  have l := stable_nhds (Metric.tendsto_nhds.mp (g X h) _ (half_pos e))
  filter_upwards [mem_nhdsWithin_of_mem_nhds l,self_mem_nhdsWithin] with Y z u
  haveI := following_nonempty (X:=Y) (s:=s) u.1 v
  have d := (g Y u).dist (tendsto_const_nhds (x:=F X))
  exact (le_of_tendsto d (z.mono fun _ t => t.le)).trans_lt (half_lt_self e)


end YMCS.Marked.XJ.Match
end

/-! ## ChoosePhysical -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LengthChange
variable {s : ℕ → Mesh 1} {l : ℕ}

def Selected (k : ℤ) (s : ℕ → Mesh 1) (F : Values) :=
  ∀ m (P : Fin m → Label), ContinuousOn (F m P) (separated m) ∧
    ∀ X ∈ separated m, (following s X).NeBot ∧
      Tendsto (fun v => Torus.reading 1 k P v.2) (following s X) (𝓝 (F m P X))

def PhysicalCompact (k : ℤ) :=
  ∀ s : ℕ → Mesh 1, Tendsto (fun i => (s i).a) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (F : Values), StrictMono φ ∧ Selected k (s ∘ φ) F

theorem choose_physical (a : OneMove l) : PhysicalCompact l := by
  intro s v
  have u : Tendsto (fun i => (s i).a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨v,Eventually.of_forall fun i => (s i).pos⟩
  obtain ⟨φ,W,m,c,_,_,_⟩ := compactness
    (physical_pair_bound ((one_move_iff _).mpr a)) u
  obtain ⟨ψ,p,t⟩ := common_subsequence a (s ∘ φ) (v.comp m.tendsto_atTop)
  have g (n : ℕ) (P : Fin n → Label) :
      SelectedReturns (s ∘ (φ ∘ ψ)) (Torus.reading 1 l P) :=
    selected_continuity (v.comp (m.comp p).tendsto_atTop) fun _ h =>
      reference_along (scale_sub (s:=s ∘ φ) p c) t h P
  unfold SelectedReturns at g
  choose F f using g
  exact ⟨φ ∘ ψ,F,m.comp p,f⟩

theorem PhysicalCompact.negative (h : PhysicalCompact k) : PhysicalCompact (-k) := by
  intro s v
  obtain ⟨φ,F,p,t⟩ := h s v
  refine ⟨φ,fun n P X => star (F n P X),p,fun n P => ⟨(t n P).1.star,fun X d => ?_⟩⟩
  obtain ⟨q,z⟩ := (t n P).2 X d
  exact ⟨q,z.star.congr fun o => (reading_neg 1 k P o.2).symm⟩

theorem physical_compactness (k : ℤ) (a : OneMove k.natAbs) : PhysicalCompact k := by
  have b := choose_physical a
  rw [Int.natCast_natAbs] at b
  rcases le_total 0 k with h|h
  · rwa [abs_of_nonneg h] at b
  rw [abs_of_nonpos h] at b
  simpa only [neg_neg] using b.negative


end YMCS.Marked.XJ.Match
end

/-! ## Transport -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s : ℕ → Mesh 1} {F : Values} {j : α → ℕ} {G D : α → ℝ} {g R : ℝ}

lemma Selected.along (f : Selected k s F) (h : X ∈ separated n) (P : Fin n → Label)
    (u : Tendsto j H atTop) {o : α → Observation 1 n}
    (v : Tendsto o H (approach fieldNode X)) (e : ∀ᶠ i in H, (s (j i)).a = (o i).grid.a) :
    Tendsto (fun i => Torus.reading 1 k P (o i)) H (𝓝 (F n P X)) := by
  have t : Tendsto (fun i => (j i,o i)) H (following s X) :=
    tendsto_inf.mpr ⟨u.prodMk v,tendsto_principal.mpr e⟩
  have w := ((f n P).2 X h).2.comp t
  simp only [Function.comp_def] at w
  exact w

/-- A common selected spacing in unit-coupling variables covers varying
couplings and reference lengths. The physical spacing is divided by the
coupling, as dictated by β = 4/(ag). -/
theorem Selected.moving (f : Selected k s F) (h : X ∈ separated n) (P : Fin n → Label)
    (u : Tendsto j H atTop) (hg : 0 < g) (hr : 0 < R)
    (hG : ∀ i, 0 < G i) (o : ∀ i, Observation (D i) n)
    (z : Tendsto G H (𝓝 g)) (y : Tendsto D H (𝓝 R))
    (a : Tendsto (fun i => (o i).grid.a) H (𝓝 0))
    (l : Tendsto (fun i => Torus.sample (o i)) H (𝓝 X))
    (e : ∀ᶠ i in H, (s (j i)).a = (o i).grid.a * G i) :
    Tendsto (fun i => Torus.reading (G i) k P (o i)) H (𝓝 (YMCS.Marked.transport F g R P X)) := by
  have t := z.div_const 1
  have hc := div_pos hg one_pos
  let r := fun i => YMCS.Marked.pick one_pos (mul_pos (o i).grid.pos (div_pos (hG i) one_pos))
  have b := fine one_pos a t r
  have c : ∀ᶠ i in H, (s (j i)).a = (r i).a := by
    filter_upwards [e,b] with i x t
    rw [t,div_one]
    exact x
  have m (T : Finset (Fin n)) :=
    f.along (part_live hc h T) (P ∘ slots T) u (trim_limit (r:=r) one_pos a t l T) c
  have v (i : Fin n) :=
    f.along (cube_live (mul_pos hc hr)) (fun _ => P i) u (cube_limit (r:=r) one_pos a t y) c
  rw [show YMCS.Marked.transport F g R P X = YMCS.Marked.transport F (g/1) R P X by rw [div_one]]
  refine (assemble_limit t m v).congr' ?_
  filter_upwards [b] with i w
  exact (sample_change (k:=k) (o i) P one_pos (hG i) (r i) w).symm


end YMCS.Marked.XJ.Match
end

/-! ## Necessity -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s : ℕ → Mesh 1} {F : Values}

lemma Selected.part (a : Selected k s F) (h : X ∈ separated n)
    (P : Fin n → Label) (e : Fin m ↪ Fin n) :
    ∃ z, Tendsto (fun v => Torus.reading 1 k (P ∘ e) (subObs v.2 e)) (following s X) (𝓝 z) := by
  let Y : Samples m := (X.1,X.2 ∘ e)
  have t : Y ∈ separated _ := ⟨h.1,fun _ _ p => h.2 _ _ (e.injective.ne p)⟩
  have r : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  have u : Tendsto (fun o => subObs o e) (approach fieldNode X) (approach fieldNode Y) := by
    apply tendsto_comap_iff.mpr
    exact r.fst_nhds.prodMk_nhds (r.snd_nhds.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr
      fun j => tendsto_pi_nhds.mp r.snd_nhds.snd_nhds (e j)))
  have z : ∀ᶠ v in following s X, (s v.1).a = v.2.grid.a := by
    rw [following,eventually_inf_principal]
    exact Eventually.of_forall fun _ i => i
  exact ⟨_,a.along t (P ∘ e) (following_id s X) (u.comp (following_obs s X)) z⟩

lemma Selected.center (a : Selected k s F) : ConvergesAlong k s := by
  intro n _ P X h
  have g (i : Fin n) : ∃ z, Tendsto (fun v => diffRead k P v.2 i) (following s X) (𝓝 z) := by
    let e : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨z,b⟩ := a.part h P e
    refine ⟨z,b.congr fun v => ?_⟩
    simp only [Torus.reading,subObs,Torus.moment,Fintype.prod_unique,Function.comp_apply]
    exact single_eq _ _ _ _ (grid_nz k v.2.grid)
  choose A u using fun T : Finset (Fin n) => a.part h P (slots T)
  choose B v using g
  exact ⟨assemble 1 A B,(assemble_limit tendsto_const_nhds u v).congr
    fun o => (sub_local k P o.2).symm⟩

theorem physical_iff (k : ℤ) : PhysicalCompact k ↔ OneMove k.natAbs := by
  refine ⟨fun a => (precompact_iff _).mp ?_,physical_compactness k⟩
  have b : PhysicalCompact k.natAbs := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 k with v|v
    · rwa [abs_of_nonneg v]
    rw [abs_of_nonpos v]
    exact a.negative
  intro s z
  obtain ⟨φ,F,t,d⟩ := b s z
  exact ⟨φ,t,d.center⟩


end YMCS.Marked.XJ.Match
end

/-! ## Unity -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


variable {s t : ℕ → Mesh 1} {F G : Values} {B : Set Period} {D : ∀ n, Set (Locations n)}

/-- Compare just continuous subsequential families, on countable data. -/
def UniqueOn (k : ℤ) (B : Set Period) (D : ∀ n, Set (Locations n)) : Prop :=
  ∀ (s t : ℕ → Mesh 1) (F G : Values), Selected k s F → Selected k t G →
    ∀ (n : ℕ) (P : Fin n → Label), ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
      F n P (L,A) = G n P (L,A)

theorem UniqueOn.extend (u : UniqueOn k B D) (b : BoxList B) (d : SampleLists D)
    (v : Selected k s F) (w : Selected k t G) (P : Fin n → Label) (h : X ∈ separated n) :
    F n P X = G n P X := by
  refine tendsto_nhds_unique_of_frequently_eq ((v n P).1 X h) ((w n P).1 X h) ?_
  intro f
  rw [nhdsWithin,eventually_inf_principal] at f
  obtain ⟨Y,⟨r,m,l⟩,q⟩ := ((often_tests b d h.1).and_eventually f).exists
  exact q (strict_clear m ((d n).1 l)) (u s t F G v w n P Y.1 r m Y.2 l)

lemma Selected.agrees (a : Selected k s F) (z : Realizes 1 k 1 G)
    (P : Fin n → Label) (h : X ∈ separated n) : F n P X = G n P X := by
  obtain ⟨q,p⟩ := (a n P).2 X h
  exact tendsto_nhds_unique p (((z n P).2 X h).2.comp (following_obs s X))

lemma PhysicalCompact.exists_selected (a : PhysicalCompact k) :
    ∃ (s : ℕ → Mesh 1) (F : Values), Selected k s F := by
  letI := thermal_samples (R:=1) one_pos LengthChange.unitBox (fun _ => one_pos)
  haveI : (approach (thermalNode (R:=1)) LengthChange.unitBox).IsCountablyGenerated := by
    unfold approach;infer_instance
  obtain ⟨u,v⟩ := exists_seq_tendsto (approach (thermalNode (R:=1)) LengthChange.unitBox)
  obtain ⟨φ,F,_,f⟩ := a u ((spacing _).comp v)
  exact ⟨_,F,f⟩

theorem unique_forces_limit (a : PhysicalCompact k) (b : BoxList B) (d : SampleLists D)
    (u : UniqueOn k B D) (v : Selected k s F) : Realizes 1 k 1 F := by
  intro n P
  refine ⟨(v n P).1,fun X h => ⟨field_samples one_pos _ h,?_⟩⟩
  haveI : (approach (fieldNode (R:=1)) X).IsCountablyGenerated := by
    unfold approach;infer_instance
  apply tendsto_of_subseq_tendsto
  intro o c
  have l := (grid_tends X).comp c
  obtain ⟨φ,G,m,y⟩ := a (Observation.grid ∘ o) ((spacing _).comp l)
  have e := y.along h P (o:=o ∘ φ) tendsto_id (c.comp m.tendsto_atTop)
    (Eventually.of_forall fun _ => rfl)
  rw [← u.extend b d v y P h] at e
  exact ⟨φ,e⟩



/-- The compactness and uniqueness problems are separate. The tests for
uniqueness compare the original fields, with their reference-cube centering. -/
theorem construction_iff (k : ℤ) {g R : ℝ} (p : 0 < g) (q : 0 < R)
    (b : BoxList B) (d : SampleLists D) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ UniqueOn k B D := by
  constructor
  · intro h
    obtain ⟨G,z⟩ := (fixed_iff_unit_fields k p q).mp h
    refine ⟨((reduced_target k p q d).mp h).1,?_⟩
    intro s t V W v w n P L _ l A m
    have y := strict_clear l ((d n).1 m)
    exact (v.agrees z P y).trans (w.agrees z P y).symm
  rintro ⟨a,u⟩
  have f := physical_compactness k a
  obtain ⟨s,F,v⟩ := f.exists_selected
  exact (fixed_iff_unit_fields k p q).mpr ⟨F,unique_forces_limit f b d u v⟩


end YMCS.Marked.XJ.Match
end

/-! ## RawScale -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest

lemma anomaly_units (p : 0 < β) (v : k ≠ 0) (a : ℝ) :
    unitCurrent a β k * (anomaly k / (β:ℂ)) = ((a:ℂ)^3)⁻¹ := by
  have q : (k:ℂ) ≠ 0 := by exact_mod_cast v
  have r : (β:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have h : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold unitCurrent anomaly
  by_cases b : (a:ℂ) = 0
  · simp [b]
  field_simp

theorem raw_identity (p : 0 < β) (v : k ≠ 0) (d : Detector) (a : ℝ) (x : Site N) :
    (LeafTest.discrepancy a β k d).centered β k x =
      fun U => -unitCurrent a β k * (rawGap β k d).centered β k x U := by
  rw [LeafTest.discrepancy,center_sub,LeafTest.curvature,LeafTest.insertion,center_scale,center_scale]
  simp only [rawGap,center_sub,center_scale]
  funext U
  rw [neg_mul,mul_sub,← mul_assoc (unitCurrent ..) (anomaly k / (β:ℂ)),anomaly_units p v]
  ring

def residueSquare (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :=
  sharpAt k ρ o (rawGap (beta 1 o.a) k d)^2

theorem scale_residue (v : k ≠ 0) (ρ : ℝ) (o : Mesh 1) (d : Detector) :
    sharpAt k ρ o (Rtest k o d)^2 = fee k 1 ^ 2 * (residueSquare k ρ o d / o.a^8) := by
  unfold Rtest residueSquare sharpAt size
  rw [raw_identity (beta_pos o) v,normRP_mul,norm_neg,norm_unit o.pos]
  rw [mul_pow,div_pow,← pow_mul]
  ring

lemma fee_nonzero (v : k ≠ 0) : fee k 1 ≠ 0 := by
  have h : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have q : (k:ℂ) ≠ 0 := by exact_mod_cast v
  unfold fee anomaly
  exact norm_ne_zero_iff.mpr (by simp [h,q,Complex.I_ne_zero])

theorem tracking_iff (v : k ≠ 0) (ρ : ℝ) (w : α → Mesh 1) (d : α → Detector) :
    Tendsto (fun i => sharpAt k ρ (w i) (Rtest k (w i) (d i))) H (𝓝 0) ↔
    Tendsto (fun i => residueSquare k ρ (w i) (d i) / (w i).a^8) H (𝓝 0) := by
  constructor
  · intro t
    have h := (t.pow 2).div_const (fee k 1 ^ 2)
    rw [zero_pow (by decide : 2 ≠ 0),zero_div] at h
    exact h.congr fun i => by
      rw [scale_residue v,mul_div_cancel_left₀ _ (pow_ne_zero _ (fee_nonzero v))]
  intro t
  have h := (Real.continuous_sqrt.tendsto _).comp (t.const_mul (fee k 1 ^ 2))
  rw [mul_zero,Real.sqrt_zero] at h
  exact h.congr fun i => by
    simp only [Function.comp_apply,← scale_residue v,Real.sqrt_sq (sharp_nn ..)]


end YMCS.Marked.XJ.Match
end

/-! ## Calibration -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {δ : ℝ} {F : ℝ → Prescription}

def batch (k : ℤ) (ρ : ℝ) (F : ℝ → Prescription) (L : Period) (a : ℝ) :=
  let o := referenceBox L a
  ∑ p : Label, residueSquare k ρ o ((F a).pick p) / o.a^8

def Calibrated (k : ℤ) (δ : ℝ) (B : Set Period) (F : ℝ → Prescription) :=
  ∀ L ∈ B, L ∈ sizes → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
    Tendsto (batch k ρ F L) (schedule δ) (𝓝 0)

lemma batch_test (v : k ≠ 0) (p : Label)
    (t : Tendsto (batch k ρ F L) (schedule δ) (𝓝 0)) :
    Tendsto (fun a => sharpAt k ρ (referenceBox L a)
      (Rtest k (referenceBox L a) ((F a).pick p))) (schedule δ) (𝓝 0) := by
  refine (tracking_iff v ρ (referenceBox L) (fun a => (F a).pick p)).mpr ?_
  have b (a : ℝ) (q : Label) :
      0 ≤ residueSquare k ρ (referenceBox L a) ((F a).pick q) / (referenceBox L a).a^8 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (referenceBox L a).pos.le _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun a => b a p) (fun a => single_le_sum (fun q _ => b a q) (mem_univ p))

theorem calibrated_room (v : k ≠ 0) (r : Calibrated k δ B F) (b : 2 ≤ n)
    (h : L ∈ sizes) (y : L ∈ B) {A : Locations n} (q : A ∈ distinctTimes n) :
    ∃ ρ, 0 < ρ ∧ (∀ᶠ a in schedule δ, TimeClear (blocks ρ (referenceBox L a)) univ
      (rounded (referenceBox L a) A).node) ∧ ∀ p : Label,
      Tendsto (fun a => sharpAt k ρ (referenceBox L a)
        (Rtest k (referenceBox L a) ((F a).pick p))) (schedule δ) (𝓝 0) := by
  obtain ⟨ε,t,z⟩ := rounded_room h q b
  obtain ⟨ρ,p,m,d⟩ := r L y h ε t
  refine ⟨ρ,p,?_,fun j => batch_test v j d⟩
  filter_upwards [((reference_limit h).mono_left (show schedule δ ≤ 𝓝[>] 0 from inf_le_left)).eventually z]
    with a l
  let o := referenceBox L a
  have f : blocks ρ o ≤ blocks ε o :=
    Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right m o.pos.le))
  have g : 4*blocks ρ o+10 ≤ 4*blocks ε o+10 := by omega
  exact ⟨g.trans l.1,fun i u j w e => g.trans (l.2 i u j w e)⟩


end YMCS.Marked.XJ.Match
end

/-! ## WardSchedule -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ} {F : ℝ → Prescription}

def jointTrial (k : ℤ) (F : ℝ → Prescription) (P : Fin n → Label)
    (L : Period) (A : Locations n) (a : ℝ) :=
  roundedCurrent k (F a) P A (referenceBox L a)

def WardLimits (k : ℤ) (δ : ℝ) (F : ℝ → Prescription) (B : Set Period)
    (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (jointTrial k F P L A) (schedule δ) (𝓝 z)

theorem scheduled_matching (v : k ≠ 0) (c : OneMove k) (r : Calibrated k δ B F)
    (b : 2 ≤ n) (P : Fin n → Label) (h : L ∈ sizes) (y : L ∈ B)
    {A : Locations n} (q : A ∈ distinctTimes n) :
    Tendsto (fun a => jointTrial k F P L A a - preset k P L A a) (schedule δ) (𝓝 0) := by
  obtain ⟨ρ,p,z,f⟩ := calibrated_room v r b h y q
  let o := referenceBox L
  have m : Tendsto o (schedule δ) (approach thermalNode L) := (reference_limit h).mono_left inf_le_left
  let Q := fun a i => Qtest (o a) ((F a).pick (P i))
  let J := fun a i => Jtest k (o a) ((F a).pick (P i))
  let E := fun a i => sharpAt k ρ (o a) (Rtest k (o a) ((F a).pick (P i)))
  choose C g using fun i => c.single h p (direct.pick (P i))
  have u : ∀ᶠ a in schedule δ, ∀ i ∈ univ, sharpAt k ρ (o a) (Q a i) ≤ ∑ j, |C j| := by
    rw [eventually_all_finset]
    intro i w
    filter_upwards [m.eventually (g i)] with a t
    have d : Q a i = Qtest (o a) (direct.pick (P i)) := by
      unfold Q Qtest
      rw [(F a).valid,direct.valid]
    rw [d]
    exact t.trans ((le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (C j)) w))
  have e : ∀ᶠ a in schedule δ, ∀ i ∈ univ, sharpAt k ρ (o a) ((J a i).sub (Q a i)) ≤ ∑ j, E a j := by
    refine Eventually.of_forall fun a i w => ?_
    rw [sharp_rev]
    exact single_le_sum (f:=E a) (fun j _ => sharp_nn ..) w
  have t : Tendsto (fun a => ∑ i, E a i) (schedule δ) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => f (P i))
  have l := all_orders k h p m (fun a => (rounded (o a) A).node) J Q z u e t
  refine l.congr fun a => congrArg (jointTrial k F P L A a - ·) ?_
  unfold trial Q Qtest centeredProduct
  simp only [curvature_eq,(F a).valid]
  rfl

/-- Single-residual calibration on the prescribed schedule suffices.
The orientation for a mixed label may itself depend on the spacing. -/
theorem ward_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (d : SampleLists D) (p : 0 < δ)
    (r : Calibrated k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ WardLimits k.natAbs δ F B D := by
  rw [scheduled_target k u v b d p]
  refine and_congr_right fun a => ?_
  unfold ScheduledLimits WardLimits
  refine forall_congr' fun n => forall_congr' fun t => forall_congr' fun P =>
    forall_congr' fun L => forall_congr' fun y => forall_congr' fun l =>
      forall_congr' fun A => forall_congr' fun f => ?_
  have m : (k.natAbs:ℤ) ≠ 0 := by rw [Int.natCast_natAbs]; exact abs_ne_zero.mpr h
  exact (exchange_limit (A:=jointTrial k.natAbs F P L A) (B:=preset k.natAbs P L A)
    (scheduled_matching m a r t P l y ((d n).1 f))).symm


end YMCS.Marked.XJ.Match
end

/-! ## BestFit -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}


def overlap (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  (innerRP β k F G + conj (innerRP β k G F))/2

def coefficient (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  overlap β k F G / (normRP β k G:ℂ)^2

def leftOver (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  normRP β k F ^ 2 - ‖overlap β k F G‖^2 / normRP β k G ^ 2

lemma early_times (f : Early e F) (c : ℂ) : Early e (fun U => c * F U) :=
  ⟨continuous_const.mul f.1,fun U => congrArg (c * ·) (f.2 U)⟩

lemma cross_times (β : ℝ) (k : ℤ) (F G : Field N → ℂ) (c : ℂ) :
    innerRP β k F (fun U => c * G U) = conj c * innerRP β k F G ∧
      innerRP β k (fun U => c * G U) F = c * innerRP β k G F := by
  constructor <;> rw [innerRP,innerRP,← expect_factor] <;>
    apply congrArg (expectation _ _) <;> funext U <;> (try simp only [map_mul]) <;> ring

lemma rp_quadratic (b : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) (c : ℂ) :
    normRP β k (fun U => F U - c * G U)^2 =
      normRP β k F ^ 2 + ‖c‖^2 * normRP β k G ^ 2 - 2 * (conj c * overlap β k F G).re := by
  have h := early_times g c
  rw [(f.sub h).square b k,inner_sub_left β k f.1 h.1 (f.sub h).1,
    inner_sub_right β k f.1 h.1 f.1,inner_sub_right β k f.1 h.1 h.1,
    (cross_times β k F G c).1,(cross_times β k F G c).2,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,← f.square b k,← h.square b k,normRP_mul,mul_pow]
  rw [overlap,← mul_div_assoc,Complex.div_ofNat_re,mul_add,Complex.add_re,
    ← map_mul,Complex.conj_re]
  ring

lemma fit_formula (A r : ℝ) (z c : ℂ) (h : r = 0 → z = 0) :
    A + ‖c‖^2 * r^2 - 2 * (conj c * z).re =
      (A - ‖z‖^2/r^2) + r^2 * ‖c - z / (r:ℂ)^2‖^2 := by
  by_cases e : r = 0
  · simp [h e,e]
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im]
  field_simp
  ring



/-- Least squares in the reflected seminorm, including a null current.
Division by zero is interpreted as zero, so the null case keeps the entire clover cost. -/
theorem best_fit (b : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) (c : ℂ) :
    normRP β k (fun U => F U - c * G U)^2 =
      leftOver β k F G + normRP β k G ^ 2 * ‖c - coefficient β k F G‖^2 := by
  rw [rp_quadratic b k f g]
  refine fit_formula _ _ _ _ (fun r => ?_)
  have m := rp_schwarz b k f g
  have n := rp_schwarz b k g f
  rw [r,mul_zero,norm_le_zero_iff] at m
  rw [r,zero_mul,norm_le_zero_iff] at n
  simp [overlap,m,n]

lemma leftOver_nn (b : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) :
    0 ≤ leftOver β k F G := by
  have t := best_fit b k f g (coefficient β k F G)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at t
  exact t ▸ sq_nonneg _


end YMCS.Marked.XJ.Match
end

/-! ## Projection -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest

def fieldAt (k : ℤ) (ρ : ℝ) (o : Mesh 1) (A : LeafTest) :=
  A.centered (beta 1 o.a) k (edge (shortShape ρ o) (blocks ρ o))

def factorAt (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :=
  coefficient (beta 1 o.a) k (fieldAt k ρ o (Qtest o d)) (fieldAt k ρ o (Jtest k o d))

def remainderAt (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :=
  leftOver (beta 1 o.a) k (fieldAt k ρ o (Qtest o d)) (fieldAt k ρ o (Jtest k o d))

def errorSize (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) (c : ℂ) :=
  sharpAt k ρ o ((Qtest o d).sub ((Jtest k o d).scale c))

theorem fit_detector (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) (c : ℂ) :
    errorSize k ρ o d c ^ 2 = remainderAt k ρ o d +
      sharpAt k ρ o (Jtest k o d) ^ 2 * ‖c - factorAt k ρ o d‖^2 := by
  unfold errorSize sharpAt size
  rw [center_sub,center_scale]
  exact best_fit (beta_pos o).le k
    ((Qtest o d).edge_safe _ _ (paired_time ..) (edge_cut ρ o))
    ((Jtest k o d).edge_safe _ _ (paired_time ..) (edge_cut ρ o)) c

lemma minimum_error (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :
    errorSize k ρ o d (factorAt k ρ o d) ^ 2 = remainderAt k ρ o d := by
  rw [fit_detector,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]

lemma least_error (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :
    0 ≤ remainderAt k ρ o d ∧ ∀ c, remainderAt k ρ o d ≤ errorSize k ρ o d c ^ 2 := by
  refine ⟨(minimum_error ..) ▸ sq_nonneg _,fun c => ?_⟩
  rw [fit_detector]
  exact le_add_of_nonneg_right (by positivity)

/-- A complete obstruction test for unrestricted multiplicative renormalization
in this single reflected norm. A fit may depend on the auxiliary geometry. -/
theorem scalar_possible (k : ℤ) (ρ : ℝ) (w : α → Mesh 1) (p : α → Detector) :
    (∃ c : α → ℂ, Tendsto (fun i => errorSize k ρ (w i) (p i) (c i)) H (𝓝 0)) ↔
      Tendsto (fun i => remainderAt k ρ (w i) (p i)) H (𝓝 0) := by
  constructor
  · rintro ⟨c,t⟩
    have l := t.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => (least_error ..).1) (fun _ => (least_error ..).2 _)
  intro t
  have l := (Real.continuous_sqrt.tendsto _).comp t
  rw [Real.sqrt_zero] at l
  refine ⟨fun i => factorAt k ρ (w i) (p i),l.congr fun i => ?_⟩
  simp only [Function.comp_apply,← minimum_error]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)


end YMCS.Marked.XJ.Match
end

/-! ## SplitFit -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest

def normalizationCost (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :=
  sharpAt k ρ o (Jtest k o d) ^ 2 * ‖1 - factorAt k ρ o d‖^2

theorem unity_split (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :
    sharpAt k ρ o (Rtest k o d)^2 = remainderAt k ρ o d + normalizationCost k ρ o d := by
  rw [normalizationCost,← fit_detector]
  unfold errorSize Rtest sharpAt size LeafTest.discrepancy Qtest Jtest
  rw [center_sub,center_sub,center_scale]
  simp only [one_mul]

theorem calibration_split (v : k ≠ 0) (ρ : ℝ) (w : α → Mesh 1) (d : α → Detector) :
    Tendsto (fun i => residueSquare k ρ (w i) (d i) / (w i).a^8) H (𝓝 0) ↔
      Tendsto (fun i => remainderAt k ρ (w i) (d i)) H (𝓝 0) ∧
      Tendsto (fun i => normalizationCost k ρ (w i) (d i)) H (𝓝 0) := by
  rw [← tracking_iff v]
  constructor
  · intro t
    have f := t.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at f
    simp only [unity_split] at f
    have m (i : α) : 0 ≤ normalizationCost k ρ (w i) (d i) := by
      unfold normalizationCost; positivity
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f
      (fun _ => (least_error ..).1) (fun i => le_add_of_nonneg_right (m i)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f m
        (fun _ => le_add_of_nonneg_left (least_error ..).1)⟩
  rintro ⟨t,l⟩
  have f := (Real.continuous_sqrt.tendsto _).comp (t.add l)
  rw [zero_add,Real.sqrt_zero] at f
  refine f.congr fun i => ?_
  simp only [Function.comp_apply,← unity_split,Real.sqrt_sq (sharp_nn ..)]


end YMCS.Marked.XJ.Match
end

/-! ## Fitted -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}

def fittedInsertion (k : ℤ) (ρ : ℝ) (o : Mesh 1) (d : Detector) :=
  (Jtest k o d).scale (factorAt k ρ o d)

def fittedTrial (k : ℤ) (ρ : ℝ) (d : ℝ → Fin n → Detector)
    (L : Period) (A : Locations n) (a : ℝ) :=
  let o := referenceBox L a
  trial k o univ (rounded o A).node (fun i => fittedInsertion k ρ o (d a i))

structure FitTest (k : ℤ) (δ : ℝ) (P : Fin n → Label) (L : Period) (A : Locations n)
    (ρ : ℝ) (d : ℝ → Fin n → Detector) : Prop where
  valid : ∀ a i, (d a i).label = P i
  pos : 0 < ρ
  fits : ∀ᶠ a in schedule δ, TimeClear (blocks ρ (referenceBox L a)) univ (rounded (referenceBox L a) A).node
  small : ∀ i, Tendsto (fun a => remainderAt k ρ (referenceBox L a) (d a i)) (schedule δ) (𝓝 0)

theorem fitted_matching {d : ℝ → Fin n → Detector} {A : Locations n}
    (c : OneMove k) (h : L ∈ sizes) (r : FitTest k δ P L A ρ d) :
    Tendsto (fun a => fittedTrial k ρ d L A a - preset k P L A a) (schedule δ) (𝓝 0) := by
  let o := referenceBox L
  have m : Tendsto o (schedule δ) (approach thermalNode L) := (reference_limit h).mono_left inf_le_left
  let Q := fun a i => Qtest (o a) (d a i)
  let J := fun a i => fittedInsertion k ρ (o a) (d a i)
  let E := fun a i => errorSize k ρ (o a) (d a i) (factorAt k ρ (o a) (d a i))
  choose C g using fun i => c.single h r.pos (direct.pick (P i))
  have u : ∀ᶠ a in schedule δ, ∀ i ∈ univ, sharpAt k ρ (o a) (Q a i) ≤ ∑ j, |C j| := by
    rw [eventually_all_finset]
    intro i w
    filter_upwards [m.eventually (g i)] with a t
    have e : Q a i = Qtest (o a) (direct.pick (P i)) := by
      unfold Q Qtest
      rw [r.valid,direct.valid]
    rw [e]
    exact t.trans ((le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (C j)) w))
  have e : ∀ᶠ a in schedule δ, ∀ i ∈ univ, sharpAt k ρ (o a) ((J a i).sub (Q a i)) ≤ ∑ j, E a j := by
    refine Eventually.of_forall fun a i w => ?_
    rw [sharp_rev]
    exact single_le_sum (f:=E a) (fun j _ => sharp_nn ..) w
  have f (i : Fin n) : Tendsto (fun a => E a i) (schedule δ) (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto _).comp (r.small i)
    rw [Real.sqrt_zero] at t
    refine t.congr fun a => ?_
    simp only [Function.comp_apply,← minimum_error]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  have t : Tendsto (fun a => ∑ i, E a i) (schedule δ) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => f i)
  have l := all_orders k h r.pos m (fun a => (rounded (o a) A).node) J Q r.fits u e t
  refine l.congr fun a => congrArg (fittedTrial k ρ d L A a - ·) ?_
  unfold trial Q Qtest centeredProduct
  simp only [curvature_eq,r.valid]
  rfl


end YMCS.Marked.XJ.Match
end

/-! ## FittedRoute -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}


open LeafTest
variable {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}

def AdmitsFit (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ ρ d, FitTest k δ P L A ρ d

def FittedLimits (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∀ ρ d, FitTest k δ P L A ρ d →
      ∃ z, Tendsto (fittedTrial k ρ d L A) (schedule δ) (𝓝 z)

lemma calibration_allows_fit (v : k ≠ 0) (b : SampleLists D) {F : ℝ → Prescription}
    (t : Calibrated k δ B F) : AdmitsFit k δ B D := by
  intro n u P L y h A f
  obtain ⟨ρ,p,g,l⟩ := calibrated_room v t u h y ((b n).1 f)
  refine ⟨ρ,fun a i => (F a).pick (P i),fun a i => (F a).valid _,p,g,?_⟩
  intro i
  exact ((calibration_split v ρ (referenceBox L) (fun a => (F a).pick (P i))).mp
    ((tracking_iff v ρ (referenceBox L) (fun a => (F a).pick (P i))).mp (l (P i)))).1

/-- A second route, permitting a fitted complex normalization on each auxiliary
box. It requires the residual after projection to vanish. It makes no
claim about the universality of the fitted coefficient. -/
theorem fitted_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) (a : AdmitsFit k.natAbs δ B D) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ FittedLimits k.natAbs δ B D := by
  rw [scheduled_target k u v b d p]
  refine and_congr_right fun c => ⟨?_,?_⟩
  · intro w n y P L q h A f ρ r e
    exact (exchange_limit (A:=fittedTrial k.natAbs ρ r L A) (B:=preset k.natAbs P L A)
      (fitted_matching c h e)).mpr (w n y P L q h A f)
  intro w n y P L q h A f
  obtain ⟨ρ,r,e⟩ := a n y P L q h A f
  exact (exchange_limit (A:=fittedTrial k.natAbs ρ r L A) (B:=preset k.natAbs P L A)
    (fitted_matching c h e)).mp (w n y P L q h A f ρ r e)


end YMCS.Marked.XJ.Match
end

/-! ## GapPairs -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


def PairSamples (l : ℕ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D 2,
    ∃ z, Tendsto (preset l (fun _ => diag 0) L A) (schedule δ) (𝓝 z)

def PairSettles (l : ℕ) (i : Axis) := Settles (localRead l (fun _ : Fin 2 => diag i))

theorem sampled_pair (v : OneMove l) (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (t : PairSamples l δ B D) : PairSettles l 0 := by
  have a : SliceControl l := (one_move_iff _).mpr v
  intro X h
  have u : ∃ᶠ A in 𝓝 X.2, A ∈ D 2 :=
    mem_closure_iff_frequently.mp ((d 2).2.2 X.2)
  refine dense_suffices a h _ (u.mono ?_)
  intro A e
  obtain ⟨z,y⟩ := discrete_enough p a (strict_clear h.1 ((d 2).1 e)) (by decide)
    (fun _ => diag 0) ((b.2 X.1 h.1).mono fun M g => t M g.1 g.2 A e)
  exact ⟨z,y.comp (round_limit (w:=id) (X:=(X.1,A)) (A:=fun _ => A) h.1 tendsto_id
    tendsto_const_nhds)⟩

lemma PairSettles.turn (v : PairSettles l i) : PairSettles l (cyc i) := by
  intro X h
  obtain ⟨z,q⟩ := v (rotateData X) (rotate_separated h)
  have e : (fun _ : Fin 2 => diag i) = backLabel ∘ (fun _ => diag (cyc i)) := by
    funext j
    change diag i = backLabel (diag (cyc i))
    fin_cases i <;> decide
  rw [e] at q
  exact ⟨z,(q.comp (rotate_limit X)).congr (fun o => rotate_local l _ o)⟩

lemma sampled_diagonals (v : OneMove l) (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (t : PairSamples l δ B D) (i : Axis) :
    ∃ Y, CircleCubes.RealizesPair l (diag i) Y := by
  have x : PairSettles l 0 := sampled_pair v p b d t
  have y : PairSettles l 1 := x.turn
  have z : PairSettles l 2 := y.turn
  have a : PairSettles l i := by fin_cases i;exact x;exact y;exact z
  have e : CircleCubes.marks (diag i) = fun _ => diag i := by
    funext j
    fin_cases j <;> rfl
  unfold CircleCubes.RealizesPair
  rw [e]
  exact (settles_iff _).mp a


end YMCS.Marked.XJ.Match
end

/-! ## GapEnvelope -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


def FourBranch (l : ℕ) (i : Axis) (Z : Samples 4 → ℂ) :=
  ∃ s : ℕ → Mesh 1, Tendsto (fun j => (s j).a) atTop (𝓝 0) ∧ ConvergesAlong l s ∧
    ContinuousOn Z (separated 4) ∧ ∀ X ∈ separated 4, (following s X).NeBot ∧
      Tendsto (fun v => localRead l (fun _ => diag i) v.2) (following s X) (𝓝 (Z X))

lemma four_extract (a : OneMove l) (i : Axis) {X : Samples 4} (h : X ∈ separated 4)
    {o : ℕ → Observation 1 4} (t : Tendsto o atTop (approach fieldNode X)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z, FourBranch l i Z ∧
      Tendsto (fun j => localRead l (fun _ => diag i) (o (φ j))) atTop (𝓝 (Z X)) := by
  let s := Observation.grid ∘ o
  have v : Tendsto (fun j => (s j).a) atTop (𝓝 0) := (spacing X.1).comp ((grid_tends X).comp t)
  obtain ⟨φ,m,q⟩ := common_subsequence a s v
  have b := v.comp m.tendsto_atTop
  obtain ⟨Z,f,g⟩ := selected_continuity (s:=s ∘ φ) (f:=localRead l (fun _ : Fin 4 => diag i))
    b (q 4 (by decide) _)
  have d : Tendsto (fun j => (j,o (φ j))) atTop (following (s ∘ φ) X) :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk (t.comp m.tendsto_atTop),
      tendsto_principal.mpr (Eventually.of_forall fun _ => rfl)⟩
  have e := (g X h).2.comp d
  simp only [Function.comp_def] at e
  exact ⟨φ,m,Z,⟨s ∘ φ,b,q,f,g⟩,e⟩

lemma envelope_bound (v : OneMove l) {X : Samples 4} (h : X ∈ separated 4) (i : Axis)
    (d : ∀ Z, FourBranch l i Z → |(Z X).re| < E) :
    ∀ᶠ o in approach fieldNode X, |(localRead l (fun _ => diag i) o).re| < E := by
  haveI : (approach (fieldNode (R:=1)) X).IsCountablyGenerated := by
    unfold approach;infer_instance
  by_contra q
  have f : ∃ᶠ o in approach fieldNode X, ¬ |(localRead l (fun _ => diag i) o).re| < E :=
    fun t => q (t.mono fun _ y => not_not.mp y)
  obtain ⟨o,g,c⟩ := exists_seq_forall_of_frequently f
  obtain ⟨φ,_,Z,w,r⟩ := four_extract v i h g
  have b := ((Complex.continuous_re.tendsto _).comp r).abs
  obtain ⟨j,p⟩ := (b.eventually (gt_mem_nhds (d Z w))).exists
  exact c (φ j) p


end YMCS.Marked.XJ.Match
end

/-! ## GapTransfer -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


/-- Growth is uniform in the choice of four-point branch. No uniqueness
or common selection across the branches is assumed. -/
def SlowBranches (l : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c,
    band n a → band n b → band n c → ∀ i e, e ≠ 2 → ∀ Z, FourBranch l i Z →
      |(Z (shapeAt a b c e)).re| ≤ C*Real.exp (δ*n)

theorem rectangle_of_branches (v : OneMove l) (h : SlowBranches l) : RectangleTest l := by
  intro μ p
  obtain ⟨C,t,g⟩ := h (μ/4) (by positivity)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [g,eventually_ge_atTop 2] with n q r
  intro a b c A B D i e x
  have y := q _ _ _ A B D i e x
  rw [show μ/4*n=μ*(n/4:ℝ) by ring] at y
  have d := separated_four (r.trans A.1) (r.trans B.1) (r.trans D.1) x
  have u := envelope_bound v d i (E:=(C+1)*Real.exp (μ*(n/4:ℝ))) fun Z w => by
    rw [add_mul,one_mul]
    exact (y Z w).trans_lt (lt_add_of_pos_right _ (Real.exp_pos _))
  filter_upwards [(arrive_four (r.trans A.1) (r.trans B.1) (r.trans D.1) x).eventually u]
    with o m
  have a₀ := A.1
  have b₀ := B.1
  have c₀ := D.1
  rw [four_read (show 0 < a by omega) (show 0 < b by omega) (show 0 < c by omega)]
  exact m.le

/-- Conditional common exclusion interval for three diagonal time laws.
Only the 00 pair requires a unique fixed-volume limit in the inputs.
All four-point branches must obey the same growth bound. -/
theorem diagonal_spectra (v : OneMove l) (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (t : PairSamples l δ B D) (s : ThermalBound.Scalar l r) (h : SlowBranches l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, CircleCubes.RealizesPair l (diag i) Y ∧
      ThermalBound.Conclusions (diag i) Y μ ∧ BoxControl.Limit (diag i) Y μ := by
  obtain ⟨μ,q,g⟩ := from_cross s (all_from_one (rectangle_of_branches v h))
  refine ⟨μ,q,fun i => ?_⟩
  obtain ⟨Y,f⟩ := sampled_diagonals v p b d t i
  exact ⟨Y,f,g i Y f⟩


end YMCS.Marked.XJ.Match
end

/-! ## SourcePair -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

def taps (k : ℤ) (j : SlotsAt k) := (j.val:ℝ)

lemma taps_ok (k : ℤ) : Function.Injective (taps k) := by
  intro j y t
  exact Fin.ext (Nat.cast_injective t)

def measuredSource (k : ℤ) (I : Fin n → Axis) (o : Observation 1 n) :=
  let β := beta 1 o.grid.a
  let μ := fun i => expectation β k (XJ.H β (o.node i) (I i))
  unitCurrent o.grid.a β k ^ n * readCube β k o.node I (taps k)
    (fun i => centeredFee (taps k) (μ i)) (fun _ => 1)

theorem measured_source (k : ℤ) (I : Fin n → Axis) (o : Observation 1 n)
    (t : Wide o.grid.sides) (h : Shell.Fits o.node) :
    measuredSource k I o = currentMoment k o.grid univ o.node (fun i => LeafTest.diagonal (I i)) := by
  have z : taps k 0 = 0 := by simp [taps]
  dsimp only [measuredSource]
  rw [current_cube t h _ I (taps_ok k) z _ continuous_const (fun _ _ _ => rfl),← expect_factor]
  unfold currentMoment trial centeredProduct moment
  apply congrArg (expectation _ _)
  funext U
  simp only [Jtest,LeafTest.diagonal,insertion_diag,current,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,mul_one]

def presetSource (k : ℤ) (I : Fin n → Axis) (L : Period) (A : Locations n) (a : ℝ) :=
  measuredSource k I (rounded (referenceBox L a) A)

theorem source_on_grid (k : ℤ) (I : Fin n → Axis) (h : X ∈ separated n) (δ : ℝ) :
    ∀ᶠ a in schedule δ, presetSource k I X.1 X.2 a =
      currentMoment k (referenceBox X.1 a) univ (rounded (referenceBox X.1 a) X.2).node
        (fun i => LeafTest.diagonal (I i)) := by
  have m : Tendsto (referenceBox X.1) (schedule δ) (approach thermalNode X.1) :=
    (reference_limit h.1).mono_left inf_le_left
  have f := round_limit (X:=X) (A:=fun _ => X.2) h.1 m tendsto_const_nhds
  filter_upwards [m.eventually (wide_eventually h.1),f.eventually (tiles_fit h)] with a t w
  exact measured_source k I _ t w


end YMCS.Marked.XJ.Match
end

/-! ## CurrentSpectrum -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

def SourcePairs (l : ℕ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D 2,
    ∃ z, Tendsto (presetSource l (fun _ => 0) L A) (schedule δ) (𝓝 z)

def CalibrateZeroAxis (l : ℕ) (δ : ℝ) (B : Set Period) :=
  ∀ L ∈ B, L ∈ sizes → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
    Tendsto (fun a => let o := referenceBox L a; residueSquare l ρ o (LeafTest.diagonal 0) / o.a^8) (schedule δ) (𝓝 0)

theorem source_comparison (c : OneMove l) (r : CalibrateZeroAxis l δ B) (v : l ≠ 0)
    (h : L ∈ sizes) (y : L ∈ B) {A : Locations n} (b : 2 ≤ n) (q : A ∈ distinctTimes n) :
    Tendsto (fun a => presetSource l (fun _ => 0) L A a - preset l (fun _ => diag 0) L A a)
      (schedule δ) (𝓝 0) := by
  obtain ⟨ε,t,z⟩ := rounded_room h q b
  obtain ⟨ρ,p,m,f⟩ := r L y h ε t
  let o := referenceBox L
  let d := LeafTest.diagonal 0
  let Q := fun a (_ : Fin n) => Qtest (o a) d
  let J := fun a (_ : Fin n) => Jtest l (o a) d
  have j : (l:ℤ) ≠ 0 := by exact_mod_cast v
  have u := (tracking_iff j ρ o (fun _ => d) (H:=schedule δ)).mpr f
  have g : Tendsto o (schedule δ) (approach thermalNode L) := (reference_limit h).mono_left inf_le_left
  have w : ∀ᶠ a in schedule δ, TimeClear (blocks ρ (o a)) univ (rounded (o a) A).node := by
    filter_upwards [g.eventually z] with a e
    have f : blocks ρ (o a) ≤ blocks ε (o a) :=
      Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right m (o a).pos.le))
    have l : 4*blocks ρ (o a)+10 ≤ 4*blocks ε (o a)+10 := by omega
    exact ⟨l.trans e.1,fun i s j y h => l.trans (e.2 i s j y h)⟩
  obtain ⟨K,k⟩ := c.single h p d
  have a := all_orders l h p g (fun a => (rounded (o a) A).node) J Q w
    ((g.eventually k).mono fun _ e _ _ => e)
    (Eventually.of_forall fun a i _ => by rw [sharp_rev]; exact le_rfl) u
  refine a.congr' ?_
  filter_upwards [source_on_grid l (fun _ => 0) (strict_clear h q) δ] with a e
  rw [e]
  refine congrArg (trial l (o a) univ (rounded (o a) A).node (J a) - ·) ?_
  unfold trial Q Qtest centeredProduct
  simp only [curvature_eq]
  rfl

lemma pair_by_source (c : OneMove l) (r : CalibrateZeroAxis l δ B) (v : l ≠ 0)
    (d : SampleLists D) : SourcePairs l δ B D ↔ PairSamples l δ B D := by
  unfold SourcePairs PairSamples
  refine forall_congr' fun L => forall_congr' fun y => forall_congr' fun h =>
    forall_congr' fun A => forall_congr' fun q => ?_
  exact exchange_limit (A:=presetSource l (fun _ => 0) L A)
    (B:=preset l (fun _ => diag 0) L A) (source_comparison c r v h y le_rfl ((d 2).1 q))

theorem source_spectra (v : OneMove l) (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (u : l ≠ 0) (f : CalibrateZeroAxis l δ B) (t : SourcePairs l δ B D)
    (s : ThermalBound.Scalar l r) (h : SlowBranches l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, CircleCubes.RealizesPair l (diag i) Y ∧
      ThermalBound.Conclusions (diag i) Y μ ∧ BoxControl.Limit (diag i) Y μ :=
  diagonal_spectra v p b d ((pair_by_source v f u d).mp t) s h


end YMCS.Marked.XJ.Match
end

/-! ## GridOnly -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

/-- Compare two different lattice realizations at identical sampled spacing.
There is no comparison between spacings in this test. -/
def GridMotion (k : ℤ) (δ : ℝ) (P : Fin n → Label) :=
  ∀ X ∈ separated n, ∀ {α : Type} {H : Filter α} (x y : α → Observation 1 n),
    Tendsto x H (midApproach δ X) → Tendsto y H (approach fieldNode X) →
    (∀ i, (x i).grid.a = (y i).grid.a) →
    Tendsto (fun i => localRead k P (x i) - localRead k P (y i)) H (𝓝 0)

def OnList (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) (P : Fin n → Label) :=
  ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (preset k P L A) (schedule δ) (𝓝 z)

lemma list_motion (m : GridMotion k δ P) (h : X ∈ separated n) :
    Tendsto (fun v : Samples n × Observation 1 n =>
        localRead k P v.2 - preset k P v.1.1 v.1.2 v.2.grid.a)
      ((𝓝 X) ×ˢ midApproach δ X) (𝓝 0) := by
  let H := (𝓝 X) ×ˢ midApproach δ X
  let w := fun v : Samples n × Observation 1 n => v.2.grid
  have v : Tendsto w H (approach thermalNode X.1) :=
    (grid_tends X).comp (tendsto_snd.mono_right (net_le _ _ _))
  have f : Tendsto Prod.fst H (𝓝 X) := tendsto_fst
  let o := fun i : Samples n × Observation 1 n => boxed i.1.1 (w i)
  let y := fun i => rounded (o i) i.1.2
  have q : Tendsto y H (approach fieldNode X) :=
    round_limit (X:=X) (A:=fun v => v.1.2) h.1 (box_limit (w:=w) h.1 f.fst_nhds
      ((spacing X.1).comp v)) f.snd_nhds
  refine (m X h Prod.snd y tendsto_snd q (fun _ => rfl)).congr' ?_
  filter_upwards [((spacing_right X.1).comp v).eventually seed_spacing] with i e
  rw [box_agree i.2.grid e]

/-- For this one order and list of labels, the only comparison between
spacings is the convergence of the prescribed countable readings. -/
theorem one_word (p : 0 < δ) (b : BoxList B) (d : SampleLists D) :
    Settles (localRead k P) ↔ GridMotion k δ P ∧ OnList k δ B D P := by
  constructor
  · intro t
    constructor
    · intro X h α H x y u v _
      obtain ⟨z,f⟩ := t X h
      have g := (f.comp (u.mono_right (net_le _ _ _))).sub (f.comp v)
      rw [sub_self] at g
      exact g
    · intro L _ h A a
      obtain ⟨z,f⟩ := t (L,A) (strict_clear h ((d n).1 a))
      exact ⟨z,f.comp (round_limit (X:=(L,A)) (A:=fun _ => A) h
        ((reference_limit h).mono_left inf_le_left) tendsto_const_nhds)⟩
  rintro ⟨m,t⟩ X h
  suffices q : ∃ z, Tendsto (localRead k P) (midApproach δ X) (𝓝 z) from
    q.imp fun _ f => recover_mid h.1 p f
  by_cases u : (midApproach δ X).NeBot
  · refine complete_limit (H:=midApproach δ X) (F:=localRead k P) (y:=X)
      (G:=fun Y o => preset k P Y.1 Y.2 o.grid.a) (list_motion m h) ?_
    refine (often_tests b d h.1).mono ?_
    intro Y e
    obtain ⟨z,f⟩ := t Y.1 e.1 e.2.1 Y.2 e.2.2
    exact ⟨z,f.comp (scheduled δ X)⟩
  rw [not_neBot.mp u]
  exact ⟨0,tendsto_bot⟩

end YMCS.Marked.XJ.Match
end

/-! ## GridSpectra -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

/-- In the direct criterion even the motion comparison can be restricted
to the discrete schedule. The reflection test is not an extra premise. -/
theorem grid_target (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (p : 0 < δ) (b : BoxList B) (d : SampleLists D) :
    FixedTorusLimit g k R ↔
      (∀ n, 2 ≤ n → ∀ P : Fin n → Label, GridMotion k.natAbs δ P) ∧
      ScheduledLimits k.natAbs δ B D := by
  rw [Orbit.centered_criterion k u v]
  constructor
  · intro t
    exact ⟨fun n y P => ((one_word p b d).mp (t n y P)).1,
      fun n y P => ((one_word p b d).mp (t n y P)).2⟩
  rintro ⟨m,t⟩ n y P
  exact (one_word p b d).mpr ⟨m n y P,t n y P⟩

def PairMotion (l : ℕ) (δ : ℝ) := GridMotion l δ (fun _ : Fin 2 => diag 0)

theorem pair_criterion (l : ℕ) (p : 0 < δ) (b : BoxList B) (d : SampleLists D) :
    PairSettles l 0 ↔ PairMotion l δ ∧ PairSamples l δ B D :=
  one_word p b d

lemma turn_pairs (x : PairSettles l 0) (i : Axis) :
    ∃ Y, CircleCubes.RealizesPair l (diag i) Y := by
  have y : PairSettles l 1 := x.turn
  have z : PairSettles l 2 := y.turn
  have a : PairSettles l i := by fin_cases i;exact x;exact y;exact z
  have e : CircleCubes.marks (diag i) = fun _ => diag i := by
    funext j
    fin_cases j <;> rfl
  unfold CircleCubes.RealizesPair
  rw [e]
  exact (settles_iff _).mp a

/-- No compactness or uniqueness for general products is necessary here.
The rectangle bound is a separate estimate on the finite-cutoff readings. -/
theorem pair_spectra (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (m : PairMotion l δ) (t : PairSamples l δ B D)
    (s : ThermalBound.Scalar l r) (h : RectangleTest l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, CircleCubes.RealizesPair l (diag i) Y ∧
      ThermalBound.Conclusions (diag i) Y μ ∧ BoxControl.Limit (diag i) Y μ := by
  obtain ⟨μ,q,g⟩ := from_cross s (all_from_one h)
  refine ⟨μ,q,fun i => ?_⟩
  obtain ⟨Y,f⟩ := turn_pairs ((pair_criterion l p b d).mpr ⟨m,t⟩) i
  exact ⟨Y,f,g i Y f⟩

end YMCS.Marked.XJ.Match
end

/-! ## OneAxis -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

/-- This only looks at one diagonal field and its reflection. -/
def AxisCap (l : ℕ) (δ : ℝ) (B : Set Period) :=
  ∀ L ∈ B, L ∈ sizes → ∀ ρ, 0 < ρ → ∃ M, ∀ᶠ a in schedule δ,
    let o := referenceBox L a
    sharpAt l ρ o (Qtest o (LeafTest.diagonal 0)) ≤ M

lemma PairSettles.norm_limit (t : PairSettles l 0) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ z, Tendsto (fun o => sharpAt l ρ o (Qtest o (LeafTest.diagonal 0)))
      (approach thermalNode L) (𝓝 z) := by
  let S := (univ : Finset (Fin 1))
  let e : Fin 2 ≃ Bool × S := Fintype.equivOfCardEq (by simp [S])
  let x := Marks.model id (singlePoint L)
  let P := fun _ : Fin 1 => diag 0
  have a := one_clear h
  have s : Slice (singlePoint L) S := one_slice L
  have v : x.Approaches (approach thermalNode L) (singlePoint L) :=
    Marks.model_limit (X:=singlePoint L) (w:=id) a.1 tendsto_id
  obtain ⟨z,g⟩ := t _ (doubled_clear (shorter_pos a.1 p) (projected a s) e)
  have f : Tendsto (gram l a.1 p P S x x) (approach thermalNode L)
      (𝓝 ((∏ i ∈ S, parity 2 (P i))*z)) := by
    refine ((g.comp (joined_limit a.1 p e v v)).const_mul _).congr fun u => ?_
    exact (congrArg (_ * ·) (cross_eq l a.1 p P x x e u)).trans (gram_formula ..).symm
  have c : Continuous (fun r : ℂ => Real.sqrt r.re) :=
    Real.continuous_sqrt.comp Complex.continuous_re
  refine ⟨_,((c.tendsto _).comp f).congr fun u => ?_⟩
  exact one_value h p l (LeafTest.diagonal 0) u

theorem PairSettles.axis_cap (t : PairSettles l 0) : AxisCap l δ B := by
  intro L _ h ρ p
  obtain ⟨z,f⟩ := t.norm_limit h p
  have g := f.comp ((reference_limit h).mono_left
    (show schedule δ ≤ 𝓝[>] 0 from inf_le_left))
  exact ⟨z+1,(g.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ u => u.le⟩

end YMCS.Marked.XJ.Match
end

/-! ## AxisCriterion -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart
variable {α ι : Type} {H : Filter α} {w : α → Mesh 1} {ρ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label}
open BoxControl
variable {l : ℕ} {s : ℕ → Mesh 1} {B : Set Period} {D : ∀ n, Set (Locations n)} {δ : ℝ}


open LeafTest

theorem axis_comparison (c : AxisCap l δ B) (r : CalibrateZeroAxis l δ B) (v : l ≠ 0)
    (h : L ∈ sizes) (y : L ∈ B) {A : Locations n} (b : 2 ≤ n) (q : A ∈ distinctTimes n) :
    Tendsto (fun a => presetSource l (fun _ => 0) L A a - preset l (fun _ => diag 0) L A a)
      (schedule δ) (𝓝 0) := by
  obtain ⟨ε,t,z⟩ := rounded_room h q b
  obtain ⟨ρ,p,m,f⟩ := r L y h ε t
  let o := referenceBox L
  let d := LeafTest.diagonal 0
  let Q := fun a (_ : Fin n) => Qtest (o a) d
  let J := fun a (_ : Fin n) => Jtest l (o a) d
  have j : (l:ℤ) ≠ 0 := by exact_mod_cast v
  have u := (tracking_iff j ρ o (fun _ => d) (H:=schedule δ)).mpr f
  have g : Tendsto o (schedule δ) (approach thermalNode L) := (reference_limit h).mono_left inf_le_left
  have w : ∀ᶠ a in schedule δ, TimeClear (blocks ρ (o a)) univ (rounded (o a) A).node := by
    filter_upwards [g.eventually z] with a e
    have f : blocks ρ (o a) ≤ blocks ε (o a) :=
      Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right m (o a).pos.le))
    have l : 4*blocks ρ (o a)+10 ≤ 4*blocks ε (o a)+10 := by omega
    exact ⟨l.trans e.1,fun i s j y h => l.trans (e.2 i s j y h)⟩
  obtain ⟨K,k⟩ := c L y h ρ p
  have a := all_orders l h p g (fun a => (rounded (o a) A).node) J Q w
    (k.mono fun _ e _ _ => e)
    (Eventually.of_forall fun a i _ => by rw [sharp_rev]; exact le_rfl) u
  refine a.congr' ?_
  filter_upwards [source_on_grid l (fun _ => 0) (strict_clear h q) δ] with a e
  rw [e]
  refine congrArg (trial l (o a) univ (rounded (o a) A).node (J a) - ·) ?_
  unfold trial Q Qtest centeredProduct
  simp only [curvature_eq]
  rfl

lemma axis_source (c : AxisCap l δ B) (r : CalibrateZeroAxis l δ B) (v : l ≠ 0)
    (d : SampleLists D) : SourcePairs l δ B D ↔ PairSamples l δ B D := by
  unfold SourcePairs PairSamples
  refine forall_congr' fun L => forall_congr' fun y => forall_congr' fun h =>
    forall_congr' fun A => forall_congr' fun q => ?_
  exact exchange_limit (A:=presetSource l (fun _ => 0) L A)
    (B:=preset l (fun _ => diag 0) L A) (axis_comparison c r v h y le_rfl ((d 2).1 q))

/-- Exact one-channel criterion given calibration. Even the auxiliary
single-insertion cap is necessary. No assumptions on higher-order motion. -/
theorem source_pair_criterion (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (v : l ≠ 0) (f : CalibrateZeroAxis l δ B) :
    PairSettles l 0 ↔ PairMotion l δ ∧ AxisCap l δ B ∧ SourcePairs l δ B D := by
  constructor
  · intro t
    obtain ⟨m,q⟩ := (pair_criterion l p b d).mp t
    exact ⟨m,t.axis_cap,(axis_source t.axis_cap f v d).mpr q⟩
  rintro ⟨m,c,q⟩
  exact (pair_criterion l p b d).mpr ⟨m,(axis_source c f v d).mp q⟩

theorem axis_source_spectra (p : 0 < δ) (b : BoxList B) (d : SampleLists D)
    (m : PairMotion l δ) (c : AxisCap l δ B) (v : l ≠ 0) (f : CalibrateZeroAxis l δ B)
    (t : SourcePairs l δ B D) (s : ThermalBound.Scalar l r) (h : RectangleTest l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, CircleCubes.RealizesPair l (diag i) Y ∧
      ThermalBound.Conclusions (diag i) Y μ ∧ BoxControl.Limit (diag i) Y μ :=
  pair_spectra p b d m ((axis_source c f v d).mp t) s h

end YMCS.Marked.XJ.Match
end
