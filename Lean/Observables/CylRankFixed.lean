import CylRankGrid

/-!
# Passing the rank test to a pair of cylinders of lengths 2n and 6n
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

def rankFactor (S : Base) (F₀ : Period → ℝ) (c : ℕ) :=
  LengthChange.factor F₀ S.x S.y (length c) (length (c+c))

lemma rank_factor_limit (S : Base) (f : Replicas.Profile l F₀) (q : 0 < c) :
    Tendsto (fun w => LengthChange.price (beta 1 w.a) l ((spatial S.px).len w) ((spatial S.py).len w)
      (cut w c) (cut w (c+c))) BoxControl.fine (𝓝 (rankFactor S F₀ c)) :=
  LengthChange.factor_limit (D:=id) (R:=fun w => cut w c) (V:=fun w => cut w (c+c))
    (A:=(spatial S.px).len) (B:=(spatial S.py).len) f BoxControl.shrinks S.px S.py
    (BoxControl.positive q) (BoxControl.positive (by omega : 0 < c+c))
    (spatial S.px).reaches (spatial S.py).reaches
    (BoxControl.count_limit q) (BoxControl.count_limit (by omega : 0 < c+c))

theorem rank_fixed (f : Replicas.Profile l F₀) (q : 0 < m) (y : 0 < δ)
    (W : Fin m → Word S) (v : 0 < c) (e : a = c+c+c)
    (p : ∀ i, Within S (W i).data ((c:ℝ)/3)) :
    RankTest m δ (bill S F₀ c (c+c)) (bill S F₀ c a) (rankFactor S F₀ c)
      (quad (family l (words W) (S.period ((a:ℝ)/3)) ((c:ℝ)/3) ((c:ℝ)/3)))
      (quad (family l (words W) (S.period ((c:ℝ)/3)) 0 0)) := by
  haveI := BoxControl.fine_live
  have A : 0 < a := by omega
  have rects (n : ℕ) (b : 0 < n) : Tendsto (rectangle (arm b) (spatial S.px) (spatial S.py))
      BoxControl.fine (approach thermalNode (S.period ((n:ℝ)/3))) := by
    rw [Base.period,← mul_div_assoc]
    exact rect_limit _ _ _ BoxControl.shrinks
  have g := rects a A
  have z (i) := (p i).later (by positivity : (0:ℝ) ≤ c/3)
    (by rw [e];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) c] : (c:ℝ)/3+c/3 ≤ a/3)
  have L := family_limit l (words W) ((c:ℝ)/3) (fun i j => (z i).clear (z j)) g
    (fun _ => rfl) (fun _ => rfl) (fun i => shifted (W i).data c) (fun _ => shifted_tracks _ v)
  have u := rects c v
  have R := family_limit l (words W) 0 (fun i j => by rw [move_zero,move_zero]; exact (p i).clear (p j)) u
    (fun _ => rfl) (fun _ => rfl) (fun i => round (W i).data) (fun i => by
      rw [move_zero];exact round_tracks _)
  exact rank_limit (toll_limit S f v (by omega : c < c+c)) (toll_limit S f v (by omega : c < a))
    (rank_factor_limit S f v) L R (rank_mesh l q y W v e p)

def rankOneFee (S : Base) (F₀ : Period → ℝ) (n : ℕ) := bill S F₀ (3*n) (3*n+3*n)
def rankTwoFee (S : Base) (F₀ : Period → ℝ) (n : ℕ) := bill S F₀ (3*n) (9*n)
def rankError (S : Base) (F₀ : Period → ℝ) (n : ℕ) := rankFactor S F₀ (3*n)

lemma rank_boxes (f : Replicas.Profile l F₀) (q : 0 < m) (y : 0 < δ) (W : Fin m → Word S) :
    ∀ᶠ n : ℕ in atTop,
      RankTest m δ (rankOneFee S F₀ n) (rankTwoFee S F₀ n) (rankError S F₀ n)
        (quad (family l (words W) (S.period (rankHalf n)) n n))
        (quad (family l (words W) (S.period n) 0 0)) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, Within S (W i).data n := by
    have z : ∀ᶠ n : ℕ in atTop, ∀ i j, (W i).data.pos j 2 < n :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [z,eventually_gt_atTop 0] with n t b
    exact fun i => ⟨by positivity,(W i).upper,t i⟩
  filter_upwards [h,eventually_gt_atTop 0] with n p a
  have e : ((↑(3*n):ℝ)/3) = n := by push_cast;ring
  have j := rank_fixed f q y W (by omega : 0 < 3*n) (by omega : 9*n=3*n+3*n+3*n)
    (fun i => by rw [e];exact p i)
  rw [e,show (↑(9*n):ℝ)/3=rankHalf n by unfold rankHalf;push_cast;ring] at j
  exact j

#print axioms rank_factor_limit
#print axioms rank_fixed
#print axioms rank_boxes

end YMCS.Marked.InfiniteBox.Cylinder
