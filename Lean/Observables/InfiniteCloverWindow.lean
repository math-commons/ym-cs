import InfiniteCloverCluster

/-!
# Finite-box tests for a surviving excitation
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

def onCube (l : ℕ) (x y : StateWord) (n : ℕ) :=
  sign y.data * physical l (pair x.data y.data) (sides n)

def boxSignal (l : ℕ) (x : StateWord) (n : ℕ) :=
  (onCube l x x n).re - (onCube l (advance x 1) x n).re -
    ((onCube l x (advance x 1) n).re - (onCube l (advance x 1) (advance x 1) n).re)

def boxVariance (l : ℕ) (x : StateWord) (n : ℕ) :=
  (onCube l x x n).re - ‖onCube l x empty n‖^2

def Approx {B : Type} [PseudoMetricSpace B] (μ : ℝ) (f : ℕ → B) (b : B) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, dist (f n) b ≤ C * exp (-μ)^n

lemma on_cube (h : AllBoxes l μ) (x y : StateWord) :
    Approx μ (onCube l x y) (kernel l x y) := by
  obtain ⟨C,v,t⟩ := h _ (pair_inj x.upper y.upper)
  refine ⟨‖sign y.data‖*C,by positivity,?_⟩
  filter_upwards [t 2] with n q
  have u := (q (sides n) (fun i => by
    have a := Nat.cast_nonneg (α:=ℝ) n
    unfold sides BoxControl.length;constructor <;> linarith)).2
  rw [dist_eq_norm] at u
  rw [onCube,kernel,gram,dist_eq_norm,← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left u (norm_nonneg _)

variable {f g : ℕ → ℝ} {a₀ b₀ : ℝ} {u : ℕ → ℂ} {b₁ : ℂ}

lemma Approx.re_part (h : Approx μ u b₁) : Approx μ (fun n => (u n).re) b₁.re := by
  obtain ⟨C,v,t⟩ := h
  refine ⟨C,v,t.mono fun n a => ?_⟩
  rw [Real.dist_eq,← Complex.sub_re]
  rw [dist_eq_norm] at a
  exact (Complex.abs_re_le_norm _).trans a

lemma Approx.diff (h : Approx μ f a₀) (k : Approx μ g b₀) :
    Approx μ (fun n => f n - g n) (a₀-b₀) := by
  obtain ⟨C,v,t⟩ := h
  obtain ⟨D,y,j⟩ := k
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [t,j] with n w z
  rw [add_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add w z)

lemma Approx.norm_sq (p : 0 < μ) (h : Approx μ u b₁) :
    Approx μ (fun n => ‖u n‖^2) (‖b₁‖^2) := by
  obtain ⟨C,v,t⟩ := h
  refine ⟨C*(2*‖b₁‖+C),by positivity,?_⟩
  filter_upwards [t] with n a
  have g := (abs_norm_sub_norm_le (u n) b₁).trans (by simpa only [dist_eq_norm] using a)
  have j := a.trans (mul_le_of_le_one_right v (pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr p.le))))
  have w : ‖u n‖+‖b₁‖ ≤ 2*‖b₁‖+C := by
    rw [dist_eq_norm] at j
    linarith [(abs_le.mp ((abs_norm_sub_norm_le (u n) b₁).trans j)).2]
  rw [Real.dist_eq,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖u n‖+‖b₁‖)]
  exact (mul_le_mul w g (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma Approx.limit (p : 0 < μ) (h : Approx μ f a₀) :
    Tendsto f atTop (𝓝 a₀) := by
  obtain ⟨C,_,t⟩ := h
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos p))).const_mul C
  rw [mul_zero] at e
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _ => dist_nonneg) t

#print axioms on_cube
#print axioms Approx.re_part
#print axioms Approx.diff
#print axioms Approx.norm_sq
#print axioms Approx.limit

end YMCS.Marked.InfiniteBox
