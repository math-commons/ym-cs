import InfiniteCloverWindow

/-!
# A subexponential lower bound on fixed insertions suffices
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

def Detected (f : ℕ → ℝ) := ∀ ρ : ℝ, 0 < ρ → ∃ᶠ n in atTop, exp (-ρ)^n < f n

lemma Approx.detect {f : ℕ → ℝ} {a : ℝ} (p : 0 < μ) (h : Approx μ f a) :
    Detected f ↔ 0 < a := by
  have v := h.limit p
  constructor
  · intro t
    by_contra! u
    obtain ⟨C,_,e⟩ := h
    have y := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by linarith : -(μ/2)<0))).const_mul C
    rw [mul_zero] at y
    obtain ⟨n,b,r,w⟩ := ((t _ (half_pos p)).and_eventually
      (e.and (y.eventually (gt_mem_nhds zero_lt_one)))).exists
    rw [Real.dist_eq] at r
    have g := mul_le_mul_of_nonneg_right w.le (pow_nonneg (exp_pos (-(μ/2))).le n)
    rw [mul_assoc,← mul_pow,← exp_add,show -(μ/2)+ -(μ/2) = -μ by ring,one_mul] at g
    linarith [(abs_le.mp r).2]
  intro t ρ q
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos q))).eventually_lt v t).frequently

lemma signal_read (s : Scalar l r) (x : StateWord) :
    curvature l x 0 = (kernel l x x).re - (kernel l (advance x 1) x).re -
      ((kernel l x (advance x 1)).re - (kernel l (advance x 1) (advance x 1)).re) := by
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  rw [at_zero B t.products t.shifts,CommonTime.delta,t.shifts.2]
  have u := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (ψ x - ψ (advance x 1))
  have h := congrArg Complex.re u
  simp only [_root_.inner_sub_left,_root_.inner_sub_right,t.products.inner,Complex.sub_re,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at h
  linarith only [h]

lemma signal_error (s : Scalar l r) (h : AllBoxes l μ) (x : StateWord) :
    Approx μ (boxSignal l x) (curvature l x 0) := by
  rw [signal_read s]
  exact ((on_cube h _ _).re_part.diff (on_cube h _ _).re_part).diff
    ((on_cube h _ _).re_part.diff (on_cube h _ _).re_part)

theorem detected_signal (s : Scalar l r) :
    Survives l ↔ ∃ x, Detected (boxSignal l x) := by
  obtain ⟨μ,p,h⟩ := all_boxes s
  exact exists_congr fun x => ((signal_error s h x).detect p).symm

theorem detected_covariance (s : Scalar l 1) :
    Survives l ↔ ∃ x, Detected (boxVariance l x) := by
  obtain ⟨μ,p,h⟩ := all_boxes s
  rw [variance_iff s]
  exact exists_congr fun x =>
    (((on_cube h x x).re_part.diff ((on_cube h x empty).norm_sq p)).detect p).symm

#print axioms Approx.detect
#print axioms signal_read
#print axioms signal_error
#print axioms detected_signal
#print axioms detected_covariance

end YMCS.Marked.InfiniteBox
