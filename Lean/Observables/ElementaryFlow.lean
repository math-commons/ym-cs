import ElementarySymmetry

/-!
# Positive-time evolution cannot erase a nonzero vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}

lemma half_zero (A : CommonTime.Flow E) (y : E) (t : ℝ≥0) (h : A.T t y = 0) :
    A.T (t/2) y = 0 := by
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [A.symm,← A.law,add_halves,h,inner_zero_right]

theorem flow_faithful (g : Theory l A φ) (t : ℝ≥0) : Function.Injective (A.T t) := by
  intro x y h
  have u (n : ℕ) : A.T (t/2^n) (x-y) = 0 := by
    induction n with
    | zero => rw [pow_zero,div_one,map_sub,h,sub_self]
    | succ n ih =>
      rw [pow_succ,← div_div]
      exact half_zero A _ _ ih
  have d : Tendsto (fun n : ℕ => t/2^n) atTop (𝓝 0) :=
    by
      have v := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ≥0) ≤ 2⁻¹)
        (by norm_num)).const_mul t
      simpa only [mul_zero,inv_pow,div_eq_mul_inv] using v
  have v := ((g.continuous (x-y)).tendsto 0).comp d
  rw [A.start] at v
  exact sub_eq_zero.mp (tendsto_nhds_unique v (tendsto_const_nhds.congr fun n => (u n).symm))

lemma invariant_earlier (g : Theory l A φ) (x : E) (t : ℝ≥0)
    (h : invariant A (A.T t x)) : invariant A x := by
  intro s
  apply flow_faithful g t
  rw [← A.law,add_comm,A.law,h]

lemma stationary (g : Theory l A φ) (x : StateWord) :
    invariant A (φ x) ↔ curvature l x 0 ≤ 0 := by
  rw [at_zero A g.products g.shifts,CommonTime.delta]
  constructor
  · intro a
    rw [a,sub_self,norm_zero]
    norm_num
  intro a
  exact CommonTime.invariant_of_one A (sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))))).symm

#print axioms half_zero
#print axioms flow_faithful
#print axioms invariant_earlier
#print axioms stationary

end YMCS.Marked.InfiniteBox.Elementary
