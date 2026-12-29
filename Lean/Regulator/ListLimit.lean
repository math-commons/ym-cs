import Activities

/-!
# Removing the list cutoff at fixed lattice volume

All constants for the logarithm concern one specified index. A bound
exponential in the number of sites is used solely to prove convergence
of the undivided sums, before passing to one-index ratios.
-/

open Filter Finset YMCS.Activities
open scoped Ring Topology

namespace YMCS.ListLimit

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
  [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
  {S : κ → Finset ι} {w : κ → ℝ} {a : Finset κ → R} {ε : ℝ}

noncomputable section

/-- All finite truncations use one weight function and the same gain. -/
def Admits (S : κ → Finset ι) (w : κ → ℝ) (a : Finset κ → R) (ε : ℝ) : Prop :=
  ∀ L, Inputs S L w a ε

/-- The sum over finite families in a fixed box, now allowing infinitely
many possible list labels. -/
def term (S : κ → Finset ι) (a : Finset κ → R) (A : Finset ι) (J : Finset κ) :=
  if sites S J ⊆ A then a J else 0

def full (S : κ → Finset ι) (a : Finset κ → R) (A : Finset ι) :=
  ∑' J, term S a A J

omit [CompleteSpace R] [NormOneClass R] in
lemma sum_list_bound (h : Admits S w a ε) {L : Finset κ} {A : Finset ι}
    (inside : sites S L ⊆ A) :
    ∑ k ∈ L, w k ≤ A.card * (1/4 : ℝ) := by
  have ne (k : κ) : (S k).Nonempty := (h {k}).nonempty k (mem_singleton_self _)
  choose o ho using ne
  have maps : ∀ k ∈ L, o k ∈ A := fun k hk => inside (term_sub S hk (ho k))
  rw [← sum_fiberwise_of_maps_to maps w]
  calc
    _ ≤ ∑ _x ∈ A, (1/4 : ℝ) := by
      refine sum_le_sum (fun i _ => ?_)
      have sub : L.filter (fun k => o k = i) ⊆ L.filter (fun k => i ∈ S k) := by
        intro k hk
        obtain ⟨hk, hi⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk, hi ▸ ho k⟩
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
      · intro k hk _
        exact (h L).nn k (mem_filter.mp hk).1
      · refine le_trans (sum_le_sum ?_) ((h L).row i)
        intro k hk
        exact le_mul_of_one_le_right ((h L).nn k (mem_filter.mp hk).1)
          (one_le_pow₀ (by norm_num))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [CompleteSpace R] in
lemma term_le (h : Admits S w a ε) (A : Finset ι) (J : Finset κ) :
    ‖term S a A J‖ ≤ ∏ k ∈ J, w k := by
  have p := prod_nonneg (fun k hk => (h J).nn k hk)
  unfold term
  split
  · by_cases hj : J = ∅
    · subst J
      simp [(h ∅).one]
    · exact ((h J).major J (Subset.rfl) hj).trans (mul_le_of_le_one_left p (h J).upper)
  · simpa using p

omit [CompleteSpace R] in
theorem absolute (h : Admits S w a ε) (A : Finset ι) :
    Summable (fun J => ‖term S a A J‖) := by
  apply summable_of_sum_le (c := Real.exp (A.card * (1/4 : ℝ))) (fun _ => norm_nonneg _)
  intro F
  let G := F.filter (fun J => sites S J ⊆ A)
  let L := G.biUnion id
  have inside : sites S L ⊆ A := by
    intro i hi
    obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
    obtain ⟨J,hJ,hkJ⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp hJ).2 (term_sub S (show k ∈ J from hkJ) hki)
  have sub : G ⊆ L.powerset := by
    intro J hJ
    exact mem_powerset.mpr (fun k hk => mem_biUnion.mpr ⟨J,hJ,hk⟩)
  calc
    _ = ∑ J ∈ G, ‖term S a A J‖ := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro J hj hn
      have out : ¬ sites S J ⊆ A := fun hi => hn (mem_filter.mpr ⟨hj, hi⟩)
      simp [term, out]
    _ ≤ ∑ J ∈ L.powerset, ‖term S a A J‖ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ J ∈ L.powerset, ∏ k ∈ J, w k := sum_le_sum (fun J _ => term_le h A J)
    _ = ∏ k ∈ L, (1 + w k) := (prod_one_add L).symm
    _ ≤ Real.exp (∑ k ∈ L, w k) := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun k hk => add_nonneg zero_le_one ((h L).nn k hk))
        (fun k _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ _ := Real.exp_le_exp.mpr (sum_list_bound h inside)

theorem list_limit (h : Admits S w a ε) (A : Finset ι) :
    Tendsto (fun L => Z S L a A) atTop (𝓝 (full S a A)) := by
  have cofinal : Tendsto (fun L : Finset κ => L.powerset) atTop atTop := by
    apply tendsto_atTop.2
    intro F
    filter_upwards [eventually_ge_atTop (F.biUnion id)] with L hL
    intro J hJ
    exact mem_powerset.mpr (fun k hk => hL (mem_biUnion.mpr ⟨J,hJ,hk⟩))
  have hs : HasSum (term S a A) (full S a A) := (absolute h A).of_norm.hasSum
  have e (L : Finset κ) : Z S L a A = ∑ J ∈ L.powerset, term S a A J := by
    unfold Z families term
    rw [sum_filter]
  simp_rw [e]
  exact hs.comp cofinal

/-- Pass the ratios on strictly smaller sets first. This avoids taking
a limit of a nonzero number without a lower bound. -/
theorem stable (h : Admits S w a ε) (A : Finset ι) :
    IsUnit (full S a A) ∧
    ∀ x ∈ A, ‖full S a A * (full S a (A.erase x))⁻¹ʳ - 1‖ ≤ ε/2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have ratio (x : ι) (hx : x ∈ A) :
        ‖full S a A * (full S a (A.erase x))⁻¹ʳ - 1‖ ≤ ε/2 := by
      have u := (ih _ (erase_ssubset hx)).1
      have hc : ContinuousAt Ring.inverse (full S a (A.erase x)) := by
        rw [← u.unit_spec]
        exact NormedRing.inverse_continuousAt _
      have hi := hc.tendsto.comp (list_limit h (A.erase x))
      have conv := (((list_limit h A).mul hi).sub (tendsto_const_nhds (x := (1:R)))).norm
      exact le_of_tendsto conv (Filter.Eventually.of_forall
        (fun L => (deletion (h L)).ratio hx))
    refine ⟨?_, ratio⟩
    rcases A.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · subst A
      have const : (fun L => Z S L a ∅) = fun _ => 1 :=
        funext (fun L => initial (h L))
      have hl := list_limit h ∅
      rw [const] at hl
      rw [tendsto_nhds_unique hl tendsto_const_nhds]
      exact isUnit_one
    · have near := (ratio x hx).trans (show ε/2 ≤ 1/2 by linarith [(h ∅).upper])
      exact (IsUnit.mul_iff.mp (YMCS.Deletion.local_inverse near).1).1

/-- The rooted logarithm of the untruncated series, with the very same
bound as the finite approximations. -/
theorem full_log (h : Admits S w a ε) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let z := full S a A * (full S a (A.erase x))⁻¹ʳ - 1
    IsUnit (full S a A) ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ ε := by
  obtain ⟨unit,r⟩ := stable h A
  obtain ⟨hs,b⟩ := YMCS.Deletion.log_bound (r x hx)
    (show ε/2 ≤ 1/2 by linarith [(h ∅).upper])
  exact ⟨unit, hs, b.trans_eq (by ring)⟩

end
end YMCS.ListLimit
