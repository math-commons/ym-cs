import SlabRankGrid

/-!
# The rank test on two continuum boxes of aspect ratio at most three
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

variable {F₀ : Period → ℝ} {δ : ℝ}

def rankFactor (F₀ : Period → ℝ) (a c : ℕ) :=
  LengthChange.factor F₀ (length a) (length a) (length c) (length (c+c))

lemma rank_factor_limit (f : Replicas.Profile l F₀) (p : 0 < a) (q : 0 < c) :
    Tendsto (fun w => LengthChange.price (beta 1 w.a) l (full w a) (full w a)
      (cut w c) (cut w (c+c))) BoxControl.fine (𝓝 (rankFactor F₀ a c)) :=
  LengthChange.factor_limit (D:=id) (R:=fun w => cut w c) (V:=fun w => cut w (c+c))
    f BoxControl.shrinks (BoxControl.positive p) (BoxControl.positive p)
    (BoxControl.positive q) (BoxControl.positive (by omega : 0 < c+c))
    (BoxControl.count_limit p) (BoxControl.count_limit p)
    (BoxControl.count_limit q) (BoxControl.count_limit (by omega : 0 < c+c))

theorem rank_fixed (f : Replicas.Profile l F₀) (q : 0 < m) (y : 0 < δ)
    (W : Fin m → StateWord) (v : 0 < c) (e : a = c+c+c)
    (p : ∀ i, Fits (W i).data ((c:ℝ)/3))
    (h : ∀ i j, Clear (pair (W i).data (W j).data) (periods a a c)) :
    RankTest m δ (bill F₀ a a c (c+c)) (bill F₀ a a c a) (rankFactor F₀ a c)
      (quad (family l W (sides ((a:ℝ)/3)) ((c:ℝ)/3) ((c:ℝ)/3)))
      (quad (family l W (periods a a c) 0 0)) := by
  haveI := BoxControl.fine_live
  have A : 0 < a := by omega
  have g : Tendsto (grid A) BoxControl.fine (approach thermalNode (sides ((a:ℝ)/3))) := by
    rw [← cube_periods]
    exact rect_limit _ _ _ BoxControl.shrinks
  have z (i) := (p i).later (by positivity : (0:ℝ) ≤ c/3)
    (by rw [e];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) c] : (c:ℝ)/3+c/3 ≤ a/3)
  have L := family_limit l W ((c:ℝ)/3) (fun i j => (z i).clear (z j)) g
    (fun _ => rfl) (fun _ => rfl) (fun i => shifted (W i).data c) (fun _ => shifted_tracks _ v)
  have u : Tendsto (rectangle (arm v) (arm A) (arm A)) BoxControl.fine
      (approach thermalNode (periods a a c)) := rect_limit _ _ _ BoxControl.shrinks
  have R := family_limit l W 0 (fun i j => by simpa only [move_zero] using h i j) u
    (fun _ => rfl) (fun _ => rfl) (fun i => round (W i).data) (fun i => by
      rw [move_zero];exact round_tracks _)
  exact rank_limit (toll_limit f A A v (by omega : c < c+c)) (toll_limit f A A v (by omega : c < a))
    (rank_factor_limit f A v) L R (rank_mesh l q y W v e p)

def midPeriods (n : ℕ) := periods (9*n) (9*n) (3*n)
def rankHalf (n : ℕ) := 3*(n:ℝ)

def rankOneFee (F₀ : Period → ℝ) (n : ℕ) := bill F₀ (9*n) (9*n) (3*n) (3*n+3*n)
def rankTwoFee (F₀ : Period → ℝ) (n : ℕ) := bill F₀ (9*n) (9*n) (3*n) (9*n)
def rankError (F₀ : Period → ℝ) (n : ℕ) := rankFactor F₀ (9*n) (3*n)

lemma rank_boxes (f : Replicas.Profile l F₀) (q : 0 < m) (y : 0 < δ) (W : Fin m → StateWord) :
    ∀ᶠ n : ℕ in atTop,
      RankTest m δ (rankOneFee F₀ n) (rankTwoFee F₀ n) (rankError F₀ n)
        (quad (family l W (sides (rankHalf n)) n n)) (quad (family l W (midPeriods n) 0 0)) := by
  have u (k : ℕ) (p : 0 < k) : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n p) tendsto_id
  have g (i j) := (moved (pair_inj (W i).upper (W j).upper)).rooms
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, Fits (W i).data n := by
    have z : ∀ᶠ n : ℕ in atTop, ∀ i j k, |(W i).data.pos j k| < n :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [z,eventually_gt_atTop 0] with n t b
    exact fun i => ⟨by positivity,(W i).upper,t i⟩
  filter_upwards [h,eventually_gt_atTop 0,eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => ((u 3 (by decide)).eventually (g i j)).and
      ((u 9 (by decide)).eventually (g i j))))] with n p a z
  have e : ((↑(3*n):ℝ)/3) = n := by push_cast;ring
  have j := rank_fixed f q y W (by omega : 0 < 3*n) (by omega : 9*n=3*n+3*n+3*n)
    (fun i => by rw [e];exact p i) (fun i j => (shift_clear ..).mp
      (inside (moved (pair_inj (W i).upper (W j).upper)) (z i j).2 (z i j).2 (z i j).1).clear)
  rw [e,show (↑(9*n):ℝ)/3=rankHalf n by unfold rankHalf;push_cast;ring] at j
  exact j

#print axioms rank_factor_limit
#print axioms rank_fixed
#print axioms rank_boxes

end YMCS.Marked.InfiniteBox
