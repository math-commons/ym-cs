import SquareHeat

/-!
# A pressure infimum from cyclic one-axis errors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

def CubeDecay (F : Box) (μ : ℝ) :=
  ∀ K : ℝ, ∀ᶠ L in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L),
    ∀ y ∈ Set.Icc L (K*L), 8*F t x y - F (2*t) (2*x) (2*y) ≤ 14*exp (-μ*L)

theorem AxisDecay.cubes (h : AxisDecay F μ) (a : Trace F) : CubeDecay F μ := by
  intro K
  filter_upwards [h (2*K),eventually_gt_atTop 0] with L d v
  intro t ht x hx y hy
  have i {w : ℝ} (m : w ∈ Set.Icc L (K*L)) : w ∈ Set.Icc L (2*K*L) ∧
      2*w ∈ Set.Icc L (2*K*L) := by
    refine ⟨⟨m.1,?_⟩,⟨?_,?_⟩⟩ <;> linarith [m.1,m.2]
  have u := v.trans_le ht.1
  have b := v.trans_le hx.1
  have c := v.trans_le hy.1
  have g := d x (i hx).1 y (i hy).1 t ht.1
  have j := d (2*t) (i ht).2 x (i hx).1 y hy.1
  have r := d (2*y) (i hy).2 (2*t) (i ht).2 x hx.1
  have l : 0 < 2*t := by positivity
  have m : 0 < 2*y := by positivity
  rw [a.turn l b c] at g
  rw [a.turn m l b] at j
  rw [a.turn (by positivity : 0 < 2*x) m l] at r
  linarith only [g,j,r]

def prices (F : Box) : Set ℝ :=
  {q | ∃ t x y, 0 < t ∧ 0 < x ∧ 0 < y ∧ q = dens F t x y}

def floorPrice (F : Box) := sInf (prices F)

lemma prices_live (F : Box) : (prices F).Nonempty :=
  ⟨_,1,1,1,one_pos,one_pos,one_pos,rfl⟩

def margin (F : Box) (ε t x y : ℝ) := (F t x y - 2*ε)/(t*x*y)

lemma margin_step (a : 0 < t) (b : 0 < x) (c : 0 < y)
    (d : 8*F t x y - F (2*t) (2*x) (2*y) ≤ 14*ε) :
    margin F ε t x y ≤ margin F ε (2*t) (2*x) (2*y) := by
  rw [margin,margin,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ t*x*y by positivity)]

lemma margin_lower (h : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y) (q : 0 ≤ ε)
    (g : ∀ n : ℕ, 8*F (2^n*t) (2^n*x) (2^n*y) -
      F (2*(2^n*t)) (2*(2^n*x)) (2*(2^n*y)) ≤ 14*ε) :
    margin F ε t x y ∈ lowerBounds (prices F) := by
  have u (n : ℕ) : margin F ε t x y ≤ margin F ε (2^n*t) (2^n*x) (2^n*y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,mul_assoc,mul_assoc]
      exact ih.trans (margin_step (by positivity) (by positivity) (by positivity) (g n))
  rintro _ ⟨r,s,w,i,j,k,rfl⟩
  have v := (side_top a).eventually (eventually_ge_atTop r)
  have l := (side_top b).eventually (eventually_ge_atTop s)
  have m := (side_top c).eventually (eventually_ge_atTop w)
  obtain ⟨n,d,e,f⟩ := (v.and (l.and m)).exists
  refine (u n).trans (le_trans ?_ (dens_anti h i j k d e f))
  unfold margin LimitRank.dens side
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

#print axioms AxisDecay.cubes
#print axioms prices_live
#print axioms margin_step
#print axioms margin_lower

end YMCS.Five.Exterior.Slab
