import CrossingPath

/-!
# Geometric tails for the paths in changing Hilbert spaces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

variable {q : ℝ} {u : ℕ → E}

omit [InnerProductSpace ℂ E] in
lemma walk (j : q < 1)
    (a : ∀ k < n, ‖u (k+1) - u k‖ ≤ C*q^k) {s t : ℕ}
    (g : s ≤ t) (b : t ≤ n) : ‖u t - u s‖ ≤ C/(1-q)*(q^s-q^t) := by
  induction t, g using Nat.le_induction with
  | base => simp
  | succ t e ih =>
    have k := a t b
    have v := ih (by omega)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u t) _).trans ((add_le_add k v).trans_eq ?_)
    rw [pow_succ]
    field_simp [(sub_pos.mpr j).ne']
    ring

def Starts (l : ℕ) (x : StateWord) (B : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∀ u : ℕ → WalkSpace n, Matches l x x n u u →
    (∀ s t : ℕ, s ≤ t → t ≤ n → ‖u t - u s‖ ≤ f s) ∧
    (∀ s ≤ n, ‖u s‖ ≤ B)

lemma stable (p : Scalar l r) (x : StateWord) :
    ∃ B : ℝ, ∃ f : ℕ → ℝ, 0 ≤ B ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Starts l x B f n := by
  obtain ⟨μ,C,v,h,e⟩ := jump_bound p x
  let q := exp (-μ)
  have i : 0 < q := exp_pos _
  have j : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos v)
  let f := fun k : ℕ => C/(1-q)*q^k
  have b : 0 ≤ C/(1-q) := div_nonneg h (sub_nonneg.mpr j.le)
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one i.le j).const_mul (C/(1-q))
  rw [mul_zero] at y
  let z := response l x (0+0)+1
  refine ⟨f 0+√z,f,add_nonneg (mul_nonneg b (pow_nonneg i.le _)) (sqrt_nonneg _),y,?_⟩
  filter_upwards [e,(response_limit p x 0 0).eventually (gt_mem_nhds (lt_add_one _))] with n m o
  intro u a
  have step (k) (w : k < n) : ‖u (k+1)-u k‖ ≤ C*q^k :=
    le_of_sq_le_sq (by rw [norm_jump a w];exact m k w.le) (by positivity)
  have d (s t : ℕ) (g : s ≤ t) (k : t ≤ n) : ‖u t-u s‖ ≤ f s :=
    (walk j step g k).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg i.le t)) b)
  refine ⟨d,fun s k => (norm_le_norm_sub_add _ (u 0)).trans
    (add_le_add (d _ _ (Nat.zero_le _) k) (le_sqrt_of_sq_le ?_))⟩
  rw [← self_real,a 0 (Nat.zero_le _) 0 (Nat.zero_le _)]
  simp only [readAt,entry,advance,NNReal.coe_natCast]
  exact o.le

#print axioms walk
#print axioms stable

end YMCS.Marked.InfiniteBox.Crossing
