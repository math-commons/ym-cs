import MultipleProduct

/-!
# The empty word detects every nonzero positive stationary direction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}

def Cone (A : CommonTime.Flow E) (φ : StateWord → E) (v : E) :=
  ∀ u, 0 ≤ ⟪v,state A φ u⟫_ℂ

lemma no_slope {x y : ℂ} (h : ∀ t : ℝ, 0 ≤ x + (t:ℂ)*y) : y = 0 := by
  have a := (Complex.nonneg_iff.mp (h 0)).2
  have b := (Complex.nonneg_iff.mp (h 1)).2
  simp at a b
  apply Complex.ext
  · rw [Complex.zero_re]
    by_contra i
    have w := (Complex.nonneg_iff.mp (h ((-1-x.re)/y.re))).1
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,div_mul_cancel₀ _ i] at w
    linarith
  rw [Complex.zero_im]
  linarith

lemma no_cross {x y z : ℂ} (h : ∀ a : ℂ, 0 ≤ x + conj a*y + a*z) : y = 0 := by
  have v (a : ℂ) : conj a*y + a*z = 0 := by
    refine no_slope (x:=x) fun t => ?_
    have g := h (t*a)
    rw [map_mul,Complex.conj_ofReal] at g
    convert g using 1
    ring
  have i := v 1
  have j := v Complex.I
  rw [map_one,one_mul,one_mul] at i
  rw [Complex.conj_I,neg_mul,← mul_neg,← mul_add] at j
  exact (by linear_combination (i - (mul_eq_zero.mp j).resolve_left Complex.I_ne_zero) / 2)

lemma empty_state (g : Theory l A φ) : state A φ rightUnit = φ empty := by
  rw [state,at_unit g]
  exact (vac_proj _ _).mpr g.vacuum.2

lemma faithful (g : Theory l A φ) {v : E} (k : v ∈ fixedSpace A)
    (h : Cone A φ v) (z : ⟪v,φ empty⟫_ℂ = 0) : v = 0 := by
  apply test_ext g
  intro w
  have d (u : Packet) : ⟪v,form A φ u rightUnit⟫_ℂ = 0 := by
    apply no_cross (x:=⟪v,state A φ u⟫_ℂ) (z:=⟪v,form A φ rightUnit u⟫_ℂ)
    intro a
    have r := h (.plus u (.weight a rightUnit))
    have b : form A φ rightUnit rightUnit = φ empty := empty_state g
    rw [state,add_left,add_right,add_right,scale_right,scale_left,scale_left,scale_right,b,
      _root_.inner_add_right,_root_.inner_add_right,_root_.inner_add_right,inner_smul_right,
      inner_smul_right,inner_smul_right,inner_smul_right,z,mul_zero,mul_zero,add_zero] at r
    exact r
  have b := d (.atom w)
  rw [at_unit g,run] at b
  have u := vac_rest A (φ w) v ((fixed_iff _).mp k)
  rw [_root_.inner_sub_right,b,sub_zero] at u
  rw [← inner_conj_symm,u,map_zero,inner_zero_right]

#print axioms no_slope
#print axioms no_cross
#print axioms empty_state
#print axioms faithful

end YMCS.Marked.InfiniteBox.Multiples
