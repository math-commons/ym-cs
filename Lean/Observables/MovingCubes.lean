import MovingSlab

/-!
# A common exponential rate and prefactor on all placements with one seed bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}

lemma Attaches.cubes (h : Attaches l j C μ H) (v : 0 < μ) (a : 0 ≤ H) (s : Scalar l r) :
    ∀ᶠ n in atTop, ∀ {m : ℕ} (P : Plan m), Start l P j C →
      dist (view l P n n n) (plane l P) ≤ 2*H*exp (-μ)^n/(1-exp (-μ)) := by
  obtain ⟨N,b⟩ := eventually_atTop.mp (h.step v a)
  filter_upwards [eventually_ge_atTop N] with n q
  intro m P w
  let F (i : ℕ) := view l P (i+n) (i+n) (i+n)
  have y : Tendsto F atTop (𝓝 (plane l P)) :=
    (cube_limit s w.1.1).comp (tendsto_add_atTop_nat n)
  have o (i) : dist (F i) (F (i+1)) ≤ 2*H*exp (-μ)^n*exp (-μ)^i := by
    rw [mul_assoc,← pow_add,add_comm n]
    unfold F
    rw [show i+1+n=i+n+1 by omega]
    exact b (i+n) (by omega) P w
  simpa only [F,zero_add,pow_zero,mul_one] using
    dist_le_of_le_geometric_of_tendsto _ _ (exp_lt_one_iff.mpr (neg_neg_of_pos v)) o y 0

def Common (l j : ℕ) (C μ H : ℝ) :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∀ {m : ℕ} (P : Plan m), Start l P j C →
    ∀ L, Range n M L → Clear P L ∧ dist (physical l P L) (plane l P) ≤ H*exp (-μ)^n

theorem uniform_cubes (s : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ j in atTop, ∀ C : ℝ, 0 ≤ C →
      ∃ H : ℝ, 0 ≤ H ∧ Common l j C μ H := by
  obtain ⟨μ,v,h⟩ := uniform_slab s
  refine ⟨μ,v,?_⟩
  filter_upwards [h] with j y
  intro C c
  obtain ⟨H,a,b⟩ := y C c
  have x : 0 < 1-exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos v))
  refine ⟨H+2*H/(1-exp (-μ)),by positivity,fun M => ?_⟩
  filter_upwards [b M,b.cubes v a s] with n d e
  intro m P w L t
  obtain ⟨g,i⟩ := d P w L t
  refine ⟨g.clear,?_⟩
  rw [add_mul,div_mul_eq_mul_div]
  exact (dist_triangle _ _ _).trans (add_le_add i (e P w))

#print axioms Attaches.cubes
#print axioms uniform_cubes

end YMCS.Marked.InfiniteBox
