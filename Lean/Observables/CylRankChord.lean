import CylRankPositive
import CylRankRate

/-!
# Weighted midpoint inequality along the long cylinder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}

variable {W : Fin m → Word S}

def wideNorm (l : ℕ) (W : Fin m → Word S) (μ : ℝ) (n j : ℕ) (z : Fin m → ℂ) :=
  timeWeight μ j * quad (family l (words W) (S.period (rankHalf n)) j j) z

lemma rank_midpoint (l : ℕ) (μ : ℝ) (a : ∀ i, Within S (move (W i).data u) H)
    (b : ∀ i, Within S (move (W i).data (u+2)) H) (z : Fin m → ℂ) (p : 0 < H) :
    let D := fun t => quad (family l (words W) (S.period H) t t) z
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

lemma rank_midpoints (l : ℕ) (μ : ℝ) (W : Fin m → Word S) (Z : ℕ → Fin m → ℂ) :
    ∀ᶠ n in atTop, Midpoints (fun j => wideNorm l W μ n j (Z n)) n := by
  choose b h using fun i => within_exists (S:=S) (W i).upper
  filter_upwards [eventually_all.mpr fun i => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (b i)),eventually_gt_atTop 0] with n v g
  intro j e
  have u : (j:ℝ)+2 ≤ n := by exact_mod_cast e
  have a (t : ℝ) (x : 0 ≤ t) (y : t ≤ j+2) (i) : Within S (move (W i).data t) (rankHalf n) :=
    (h i).later x (by unfold rankHalf;linarith [v i])
  unfold wideNorm timeWeight
  push_cast
  exact rank_midpoint l μ (a j (by positivity) (by linarith))
    (a _ (by positivity) le_rfl) (Z n) (by unfold rankHalf;positivity)

#print axioms rank_midpoint
#print axioms rank_midpoints

end YMCS.Marked.InfiniteBox.Cylinder
