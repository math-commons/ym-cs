import CrossSlabCubes

/-!
# Ordered eigenvalues from integer heat moments

The positive list at the cutoff is required only at positive integer
powers of one physical time step. This allows that step to be rounded
to lattice ticks before taking its powers.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}
variable {α : Type} {H : Filter α} {Y : α → ℕ → ℝ} {i : ℕ}

structure Approx (g : ℝ → ℝ) (Y : α → ℕ → ℝ) (H : Filter α) : Prop where
  order : ∀ᶠ u in H, (∀ i, 0 ≤ Y u i) ∧ Antitone (Y u)
  sums : ∀ m : ℕ, 0 < m → ∀ᶠ u in H, Summable (fun j => Y u j ^ (m:ℝ))
  limit : ∀ m : ℕ, 0 < m → Tendsto (fun u => ∑' j, Y u j ^ (m:ℝ)) H (𝓝 (exp (g m)))

lemma rest_bounds {m : ℕ} (p : 0 < m) (a : ∀ j, 0 ≤ X j) (b : Antitone X)
    (w : Summable (fun j => X j ^ (m:ℝ))) (v : Summable (fun j => X j ^ (1:ℝ))) (i : ℕ) :
    X i ^ (m:ℝ) ≤ rest X i m ∧ rest X i m ≤ X i ^ ((m:ℝ)-1) * rest X i 1 := by
  have q : Summable (fun j => X (j+i) ^ (m:ℝ)) := (summable_nat_add_iff i).mpr w
  have h : Summable (fun j => X (j+i) ^ (1:ℝ)) := (summable_nat_add_iff i).mpr v
  have d : (1:ℝ) ≤ m := by exact_mod_cast p
  refine ⟨?_,?_⟩
  · simpa only [zero_add,rest] using q.le_tsum 0 (fun j _ => rpow_nonneg (a (j+i)) _)
  rw [rest,rest,← tsum_mul_left]
  refine q.tsum_le_tsum ?_ (h.mul_left _)
  intro j
  rw [break_power (a (j+i)) d]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (a _) (b (Nat.le_add_left i j)) (sub_nonneg.mpr d)) (rpow_nonneg (a _) _)

lemma Approx.rest_limit (e : Approx g Y H) (a : HeatList g X)
    (v : ∀ j < i, Tendsto (fun u => Y u j) H (𝓝 (X j))) {m : ℕ} (p : 0 < m) :
    Tendsto (fun u => rest (Y u) i m) H (𝓝 (rest X i m)) := by
  have h := (e.limit m p).sub (tendsto_finsetSum (range i)
    (fun j h => (v j (mem_range.mp h)).pow m))
  have y : 0 < (m:ℝ) := by positivity
  rw [← a.sides i y] at h
  simp only [Real.rpow_natCast,add_sub_cancel_left] at h
  refine h.congr' ?_
  filter_upwards [e.sums m p] with u s
  have q := s.sum_add_tsum_nat_add i
  simp only [Real.rpow_natCast] at q
  rw [← q,add_sub_cancel_left]
  simp only [rest,Real.rpow_natCast]

lemma Approx.bounds (e : Approx g Y H) {m : ℕ} (p : 0 < m) (i : ℕ) :
    ∀ᶠ u in H, Y u i ^ (m:ℝ) ≤ rest (Y u) i m ∧
      rest (Y u) i m ≤ Y u i ^ ((m:ℝ)-1) * rest (Y u) i 1 := by
  filter_upwards [e.order,e.sums m p,e.sums 1 one_pos] with u d w l
  exact rest_bounds p d.1 d.2 w (by simpa only [Nat.cast_one] using l) _

lemma integer_dominates (p : 0 ≤ x) (d : x < y) (D : ℝ) :
    ∃ m : ℕ, 1 < (m:ℝ) ∧ x^((m:ℝ)-1)*D < y^(m:ℝ) :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (dominates p d D)).exists

theorem Approx.ordered (e : Approx g Y H) (a : HeatList g X) (i : ℕ) :
    Tendsto (fun u => Y u i) H (𝓝 (X i)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro x d
      rcases lt_or_ge x 0 with v|v
      · exact e.order.mono fun u k => v.trans_le (k.1 i)
      obtain ⟨m,p,l⟩ := integer_dominates v d (rest X i 1)
      have q : 0 < m := by exact_mod_cast (one_pos.trans p)
      have b := e.rest_limit a ih (m:=1) one_pos
      rw [Nat.cast_one] at b
      have z := (b.const_mul (x^((m:ℝ)-1))).eventually_lt (e.rest_limit a ih q)
        (l.trans_le (a.rest_lower _ (by positivity)))
      filter_upwards [e.order,e.bounds q i,z] with u f j k
      have c : 0 ≤ rest (Y u) i 1 := tsum_nonneg fun _ => rpow_nonneg (f.1 _) _
      by_contra! w
      exact k.not_ge (j.2.trans (mul_le_mul_of_nonneg_right
        (rpow_le_rpow (f.1 _) w (sub_nonneg.mpr p.le)) c))
    intro y d
    obtain ⟨m,p,l⟩ := integer_dominates (a.1 i) d (rest X i 1)
    have q : 0 < m := by exact_mod_cast (one_pos.trans p)
    have z := (e.rest_limit a ih q).eventually
      (gt_mem_nhds ((a.rest_upper i p.le).trans_lt l))
    filter_upwards [e.bounds q i,z] with u j k
    by_contra! w
    exact k.not_ge ((rpow_le_rpow ((a.1 i).trans d.le) w (by positivity)).trans j.1)

lemma witness_bound (w : Witness X r M) (a : ∀ i, 0 ≤ X i) (v : Antitone X) :
    X r ≤ exp (-M)*X 0 := by
  rcases (a r).eq_or_lt with y|y
  · exact y.symm.le.trans (mul_nonneg (exp_pos _).le (a _))
  have x : 0 < X 0 := y.trans_le (v (Nat.zero_le _))
  obtain ⟨E,e,i,B,b,m,d,T,Q,S,R,u,τ,L,D,f,h,z,p,l,q,j,o,n,c,s,t,k,g,hg⟩ := w y
  have H := operator_contraction n s c q.le t g hg (x:=L * thermal X τ r)
    (fun i => mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (rpow_le_rpow (a r) (v (Nat.le_of_lt_succ i.isLt)) p.le)
        (rpow_pos_of_pos x τ).le) l.le)
    j o
  have k' := le_of_mul_le_mul_left (H.trans (mul_le_mul_of_nonneg_left k l.le)) l
  rw [thermal,div_le_iff₀ (rpow_pos_of_pos x _),Real.exp_mul,
    ← Real.mul_rpow (exp_pos _).le x.le] at k'
  exact (rpow_le_rpow_iff (a r) (mul_pos (exp_pos _) x).le p).mp k'

theorem Approx.above [H.NeBot] (e : Approx g Y H) (a : HeatList g X)
    (v : ∀ᶠ i in H, Y i r ≤ exp (-M) * Y i 0) : Above X r M := by
  have m := le_of_tendsto_of_tendsto (e.ordered a r)
    ((e.ordered a 0).const_mul (exp (-M))) v
  apply transfer_test a one_pos
  rw [thermal,rpow_one,rpow_one,mul_one,div_le_iff₀ a.top]
  exact m

theorem Approx.transfer [H.NeBot] (e : Approx g Y H) (a : HeatList g X)
    (v : ∀ᶠ i in H, Witness (Y i) r M) : Above X r M := by
  apply e.above a
  filter_upwards [v,e.order] with i h w
  exact witness_bound h w.1 w.2

end YMCS.Five.Exterior.Slab
