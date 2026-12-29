import BoxEvolutionFlow

/-!
# A modulus of continuity for states translated through a positive time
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
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}
variable {T : ℝ≥0 → E →L[ℂ] E}
variable (A : CommonTime.Flow E)

lemma one_step (x : E) (t : ℝ≥0) : ‖x - A.T t x‖^2 ≤ ‖x‖^2 - ‖A.T t x‖^2 := by
  have u : RCLike.re ⟪x,A.T t x⟫_ℂ = ‖A.T (t/2) x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),A.symm,← A.law,add_halves]
  have y := CommonTime.decreasing A (show t/2 ≤ t by exact half_le_self (by positivity)) x
  rw [norm_sub_sq (𝕜:=ℂ),u]
  linarith [pow_le_pow_left₀ (norm_nonneg _) y 2]

lemma steps (x : E) (t : ℝ≥0) (n : ℕ) :
    (n:ℝ) * ‖A.T (n*t) (x - A.T t x)‖^2 ≤ ‖x‖^2 - ‖A.T (n*t) x‖^2 := by
  induction n with
  | zero => simp [A.start]
  | succ n ih =>
    have a := pow_le_pow_left₀ (norm_nonneg _) (CommonTime.decreasing A
      (show (n:ℝ≥0)*t ≤ (n+1:ℝ≥0)*t by rw [add_mul,one_mul];exact le_self_add) (x-A.T t x)) 2
    have b := one_step A (A.T (n*t) x) t
    rw [← A.law,add_comm t] at b
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
    rw [add_mul,one_mul]
    rw [map_sub,← A.law] at ih ⊢
    rw [add_mul,one_mul]
    linarith

lemma small_time (x : E) {s : ℝ≥0} (p : 0 < s) {ε : ℝ} (u : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, (t:ℝ) < δ → ‖A.T s x - A.T t (A.T s x)‖ < ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (‖x‖^2/ε^2)
  have v : (0:ℝ) < n := lt_of_le_of_lt (by positivity) h
  refine ⟨s/(n:ℝ),div_pos p v,fun t a => ?_⟩
  have q : (n:ℝ≥0)*t ≤ s := by
    have y := (lt_div_iff₀ v).mp a
    rw [mul_comm] at y
    exact_mod_cast y.le
  rw [← A.law,add_comm,A.law,← map_sub]
  have j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (CommonTime.decreasing A q (x-A.T t x)) 2) v.le
  by_contra! d
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le d 2) v.le
  linarith [(b.trans j).trans (steps A x t n),(div_lt_iff₀ (sq_pos_of_pos u)).mp h,
    sq_nonneg ‖A.T (n*t) x‖]


lemma orbit_cont (x : E) {s : ℝ≥0} (p : 0 < s) :
    Continuous (fun t => A.T t (A.T s x)) := by
  rw [Metric.continuous_iff]
  intro b ε u
  obtain ⟨δ,v,g⟩ := small_time A x p u
  have h (y z : ℝ≥0) (e : y ≤ z) (d : dist y z < δ) :
      dist (A.T y (A.T s x)) (A.T z (A.T s x)) < ε := by
    obtain ⟨t,rfl⟩ := exists_add_of_le e
    rw [NNReal.dist_eq,NNReal.coe_add,show (y:ℝ) - (y+t:ℝ) = -(t:ℝ) by ring,
      abs_neg,abs_of_nonneg t.coe_nonneg] at d
    rw [dist_eq_norm,A.law,← map_sub]
    exact (A.contract y _).trans_lt (g t d)
  refine ⟨δ,v,fun a e => ?_⟩
  rcases le_total a b with j|j
  · exact h a b j e
  rw [dist_comm]
  exact h b a j (by rwa [dist_comm])

lemma advance_earlier (x : StateWord) :
    ∃ (y : StateWord) (t : ℝ≥0), 0 < t ∧ advance y t = x := by
  have q : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, t < x.data.pos j 2 :=
    eventually_all.mpr fun j => (gt_mem_nhds (x.upper.2 j)).filter_mono nhdsWithin_le_nhds
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,u,h⟩ := (w.and q).exists
  have v : Upper (move x.data (-t)) := by
    refine ⟨fun _ _ e => x.upper.1 (funext fun k => add_right_cancel (congrFun e k)),fun j => ?_⟩
    change 0 < x.data.pos j 2 + clock (-t) 2
    simp only [clock,if_true];linarith [h j]
  refine ⟨⟨x.count,_,v⟩,⟨t,u.le⟩,u,?_⟩
  cases x
  simp [advance,move_add]
  change move _ (-t + t) = _
  rw [neg_add_cancel,move_zero]


theorem strong (h : Realizes l φ) (t : Acts φ A.T) (x : E) :
    Continuous (fun s => A.T s x) := by
  have f (y : E) (e : y ∈ Submodule.span ℂ (Set.range φ)) :
      Continuous (fun s => A.T s y) := by
    induction e using Submodule.span_induction with
    | mem y q =>
      obtain ⟨u,rfl⟩ := q
      obtain ⟨v,s,p,rfl⟩ := advance_earlier u
      rw [← t.2]
      exact orbit_cont A _ p
    | zero => simp [continuous_const]
    | add a b _ _ ha hb => simp only [map_add];exact ha.add hb
    | smul c a _ ha => simp only [map_smul];exact ha.const_smul c
  rw [Metric.continuous_iff]
  intro b ε u
  obtain ⟨y,e,g⟩ := h.dense.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨δ,p,j⟩ := Metric.continuous_iff.mp (f y e) b (ε/3) (by positivity)
  have q (s) : dist (A.T s x) (A.T s y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact A.contract s _
  refine ⟨δ,p,fun a r => ?_⟩
  have k := dist_triangle (A.T a x) (A.T a y) (A.T b x)
  have z := dist_triangle (A.T a y) (A.T b y) (A.T b x)
  rw [dist_comm (A.T b y)] at z
  linarith [q a,q b,j a r]

#print axioms one_step
#print axioms steps
#print axioms small_time
#print axioms orbit_cont
#print axioms advance_earlier
#print axioms strong

end YMCS.Marked.InfiniteBox
