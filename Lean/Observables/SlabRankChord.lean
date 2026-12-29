import SlabRankPositive

/-!
# Interpolation for combinations whose coefficients depend on the box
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

variable {u : ℝ} {W : Fin m → StateWord}

def wideNorm (l : ℕ) (W : Fin m → StateWord) (μ : ℝ) (n j : ℕ) (z : Fin m → ℂ) :=
  timeWeight μ j * quad (family l W (sides (rankHalf n)) j j) z

lemma rank_midpoint (l : ℕ) (μ : ℝ) (a : ∀ i, Fits (move (W i).data u) H)
    (b : ∀ i, Fits (move (W i).data (u+2)) H) (z : Fin m → ℂ) (p : 0 < H) :
    let D := fun t => quad (family l W (sides H) t t) z
    2 * (exp (2*(u+1)*μ)*D (u+1)) ≤ exp (2*u*μ)*D u + exp (2*(u+2)*μ)*D (u+2) := by
  have h := family_form l a b z (exp (u*μ)) (exp ((u+2)*μ)) p
  dsimp only at h ⊢
  rw [family_balance l a b 1,family_balance l b a (-1),
    show u+2-1=u+1 by ring,show u+2+ -1=u+1 by ring,sub_neg_eq_add,
    ← exp_add,← exp_nat_mul,← exp_nat_mul] at h
  push_cast at h
  rw [show u*μ+(u+2)*μ=2*(u+1)*μ by ring,
    ← mul_assoc 2 u,← mul_assoc 2 (u+2)] at h
  linarith only [h]

lemma rank_midpoints (l : ℕ) (μ : ℝ) (W : Fin m → StateWord) (Z : ℕ → Fin m → ℂ) :
    ∀ᶠ n in atTop, Midpoints (fun j => wideNorm l W μ n j (Z n)) n := by
  choose b h using fun i => fits_exists (W i).upper
  filter_upwards [eventually_all.mpr fun i => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (b i)),eventually_gt_atTop 0] with n v g
  intro j e
  have u : (j:ℝ)+2 ≤ n := by exact_mod_cast e
  have a (t : ℝ) (x : 0 ≤ t) (y : t ≤ j+2) (i) : Fits (move (W i).data t) (rankHalf n) :=
    (h i).later x (by unfold rankHalf;linarith [v i])
  unfold wideNorm timeWeight
  push_cast
  exact rank_midpoint l μ (a j (by positivity) (by linarith))
    (a _ (by positivity) le_rfl) (Z n) (by unfold rankHalf;positivity)

theorem interpolate_filter {F : Filter ℕ} [F.NeBot] (grows : F ≤ atTop)
    {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun n => f n j) F (𝓝 (g j)))
    (t : ∀ᶠ n in F, Midpoints (f n) n)
    (b : ∀ᶠ n in F, f n n ≤ 1) (j : ℕ) : g j ≤ g 0 := by
  have u := ((tendsto_const_nhds (x:=(1:ℝ))).sub (h 0)).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).mono_left grows)
  have y := u.const_mul (j:ℝ)
  rw [mul_zero] at y
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto ((h j).sub (h 0)) y ?_
  filter_upwards [b,t,(eventually_ge_atTop j).filter_mono grows,
    (eventually_gt_atTop 0).filter_mono grows] with n a c d e
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < (n:ℝ) by positivity),mul_comm]
  exact (c.chord j d).trans (mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity))

#print axioms rank_midpoint
#print axioms rank_midpoints
#print axioms interpolate_filter

end YMCS.Marked.InfiniteBox
