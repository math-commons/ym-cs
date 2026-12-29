import Deletion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Connected lists by exposing the indices they touch

This file starts after sorting monomials by owner. Different lists are
distinguished by their labels, even at the same owner. A family having
two lists with the same owner has amplitude zero. For upper bounds we
can count all subsets without this restriction.

The proof uses only a product bound on the list majorants, factorization
on disjoint supports and a local sum. It derives the component recursion
and the deletion hypotheses, without summing over labelled trees.
-/

open Finset

namespace YMCS.Activities

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The set of indices touched by a family of lists. -/
def sites (S : κ → Finset ι) (J : Finset κ) : Finset ι := J.biUnion S

variable {S : κ → Finset ι} {L J K P : Finset κ} {A T B : Finset ι} {x : ι}

omit [DecidableEq κ] in
theorem mem_sites : x ∈ sites S J ↔ ∃ k ∈ J, x ∈ S k := mem_biUnion

omit [DecidableEq κ] in
theorem sites_mono (S : κ → Finset ι) (h : J ⊆ K) : sites S J ⊆ sites S K := by
  intro i hi
  obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
  exact mem_sites.mpr ⟨k, h hk, hki⟩

omit [DecidableEq κ] in
theorem term_sub (S : κ → Finset ι) {k : κ} (hk : k ∈ J) : S k ⊆ sites S J :=
  fun _ hi => mem_sites.mpr ⟨k, hk, hi⟩

omit [DecidableEq κ] in
@[simp] theorem sites_empty (S : κ → Finset ι) : sites S ∅ = ∅ := by simp [sites]

theorem sites_union (S : κ → Finset ι) (J K : Finset κ) :
    sites S (J ∪ K) = sites S J ∪ sites S K := by
  exact union_biUnion

/-- A support that meets a closed set is contained in it. -/
def Closed (S : κ → Finset ι) (J : Finset κ) (B : Finset ι) : Prop :=
  ∀ k ∈ J, ∀ i ∈ S k, i ∈ B → S k ⊆ B

/-- Every connected component meets T. This includes the empty family. -/
def Reached (S : κ → Finset ι) (J : Finset κ) (T : Finset ι) : Prop :=
  ∀ B : Finset ι, T ⊆ B → Closed S J B → sites S J ⊆ B

open scoped Classical in
noncomputable def explore (S : κ → Finset ι) (L : Finset κ) (A T : Finset ι) :
    Finset (Finset κ) :=
  L.powerset.filter (fun J => sites S J ⊆ A ∧ Reached S J T)

omit [DecidableEq κ] in
theorem mem_explore : J ∈ explore S L A T ↔ J ⊆ L ∧ sites S J ⊆ A ∧ Reached S J T := by
  classical
  simp only [explore, mem_filter, mem_powerset]

omit [DecidableEq κ] in
theorem empty_mem (S : κ → Finset ι) (L : Finset κ) (A T : Finset ι) :
    ∅ ∈ explore S L A T := by
  apply mem_explore.mpr
  exact ⟨empty_subset _, by simp, fun B _ _ => by simp⟩

omit [DecidableEq κ] in
theorem empty_frontier (hn : ∀ k ∈ L, (S k).Nonempty) (A : Finset ι) :
    explore S L A ∅ = {∅} := by
  ext J
  rw [mem_singleton]
  refine ⟨fun h => ?_, fun h => h.symm ▸ empty_mem S L A ∅⟩
  obtain ⟨hj, -, reach⟩ := mem_explore.mp h
  have h0 := reach ∅ (empty_subset _) (fun _ _ _ _ hi => (notMem_empty _ hi).elim)
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨i, hi⟩ := hn k (hj hk)
  exact notMem_empty i (h0 (term_sub S hk hi))

/-- Allowed lists using the current index. -/
def atSite (S : κ → Finset ι) (L : Finset κ) (A : Finset ι) (x : ι) : Finset κ :=
  L.filter (fun k => x ∈ S k ∧ S k ⊆ A)

omit [DecidableEq κ] in
theorem incident_iff :
    P ∈ (atSite S L A x).powerset ↔ P ⊆ L ∧ sites S P ⊆ A ∧ ∀ k ∈ P, x ∈ S k := by
  rw [mem_powerset]
  constructor
  · intro h
    refine ⟨fun _ hk => (mem_filter.mp (h hk)).1, ?_,
      fun _ hk => (mem_filter.mp (h hk)).2.1⟩
    intro i hi
    obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
    exact (mem_filter.mp (h hk)).2.2 hki
  · rintro ⟨hs, ha, hx⟩ k hk
    exact mem_filter.mpr ⟨hs hk, hx k hk, (term_sub S hk).trans ha⟩

/-- Pay for all incident lists at once, and process the residual family
on a strictly smaller index set. -/
theorem split_explore (x : ι) (h : J ∈ explore S L A T) :
    let P := J.filter (fun k => x ∈ S k)
    P ∈ (atSite S L A x).powerset ∧
      J \ P ∈ explore S L (A.erase x) ((T ∪ sites S P).erase x) := by
  intro P
  obtain ⟨hj, ha, reach⟩ := mem_explore.mp h
  have pp : P ⊆ J := filter_subset _ _
  have hp : P ∈ (atSite S L A x).powerset :=
    incident_iff.mpr ⟨pp.trans hj, (sites_mono _ pp).trans ha,
      fun _ hk => (mem_filter.mp hk).2⟩
  have res : sites S (J \ P) ⊆ A.erase x := by
    intro i hi
    obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
    obtain ⟨hkj, hkp⟩ := mem_sdiff.mp hk
    refine mem_erase.mpr ⟨?_, ha (term_sub S hkj hki)⟩
    exact fun e => hkp (mem_filter.mpr ⟨hkj, e ▸ hki⟩)
  refine ⟨hp, mem_explore.mpr ⟨sdiff_subset.trans hj, res, ?_⟩⟩
  intro B hB cl
  have th : T ∪ sites S P ⊆ insert x B := by
    intro i hi
    by_cases he : i = x
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (hB (mem_erase.mpr ⟨he, hi⟩)))
  have full : Closed S J (insert x B) := by
    intro k hk i hki hi
    by_cases hkx : x ∈ S k
    · have hkp : k ∈ P := mem_filter.mpr ⟨hk, hkx⟩
      exact (term_sub S hkp).trans (subset_union_right.trans th)
    have hkr : k ∈ J \ P := mem_sdiff.mpr ⟨hk, fun h => hkx (mem_filter.mp h).2⟩
    rcases mem_insert.mp hi with h | h
    · exact (hkx (h ▸ hki)).elim
    exact (cl k hkr i hki h).trans (subset_insert _ _)
  have finished := reach (insert x B) (subset_union_left.trans th) full
  intro i hi
  exact (mem_insert.mp (finished (sites_mono S sdiff_subset hi))).resolve_left
    (mem_erase.mp (res hi)).1

theorem join_explore (hx : x ∈ T)
    (hp : P ∈ (atSite S L A x).powerset)
    (hK : K ∈ explore S L (A.erase x) ((T ∪ sites S P).erase x)) :
    P ∪ K ∈ explore S L A T ∧ Disjoint P K ∧
    (P ∪ K).filter (fun k => x ∈ S k) = P := by
  obtain ⟨hpl, hpa, hpx⟩ := incident_iff.mp hp
  obtain ⟨hkl, hka, reach⟩ := mem_explore.mp hK
  have hkx : ∀ k ∈ K, x ∉ S k := by
    intro k hk he
    exact (mem_erase.mp (hka (term_sub S hk he))).1 rfl
  refine ⟨mem_explore.mpr ⟨union_subset hpl hkl,
    by rw [sites_union]; exact union_subset hpa (hka.trans (erase_subset _ _)), ?_⟩,
    disjoint_left.mpr (fun {k} hpk hkk => hkx k hkk (hpx k hpk)), ?_⟩
  · intro B hb cl
    have allP : sites S P ⊆ B :=
      biUnion_subset.mpr (fun k hk => cl k (mem_union_left _ hk) x (hpx k hk) (hb hx))
    have allK := reach B ((erase_subset _ _).trans (union_subset hb allP))
      (fun k hk => cl k (mem_union_right _ hk))
    rw [sites_union]
    exact union_subset allP allK
  · ext k
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨h, e⟩ => h.resolve_right (fun hk => hkx k hk e),
      fun h => ⟨Or.inl h, hpx k h⟩⟩

theorem explore_sum (w : κ → ℝ) (hx : x ∈ T) (S : κ → Finset ι) (L : Finset κ)
    (A : Finset ι) :
    (∑ J ∈ explore S L A T, ∏ k ∈ J, w k) =
    ∑ P ∈ (atSite S L A x).powerset, (∏ k ∈ P, w k) *
      ∑ K ∈ explore S L (A.erase x) ((T ∪ sites S P).erase x), ∏ k ∈ K, w k := by
  let g (P : Finset κ) := explore S L (A.erase x) ((T ∪ sites S P).erase x)
  let f (z : Σ _ : Finset κ, Finset κ) := (∏ k ∈ z.1, w k) * ∏ k ∈ z.2, w k
  symm
  calc
    _ = ∑ z ∈ (atSite S L A x).powerset.sigma g, f z := by
      rw [sum_sigma]
      simp only [g, f, mul_sum]
    _ = _ := by
      apply sum_bij (fun z _ => z.1 ∪ z.2)
      · intro z hz
        exact (join_explore hx (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).1
      · rintro ⟨P, K⟩ h ⟨Q, U⟩ h' he
        change P ∪ K = Q ∪ U at he
        obtain ⟨_, d, r⟩ := join_explore hx (mem_sigma.mp h).1 (mem_sigma.mp h).2
        obtain ⟨_, d', r'⟩ := join_explore hx (mem_sigma.mp h').1 (mem_sigma.mp h').2
        have pq : P = Q :=
          r.symm.trans ((congrArg (Finset.filter (fun k => x ∈ S k)) he).trans r')
        subst Q
        have ku : K = U := by
          ext k
          constructor
          · intro hk
            have hmem := mem_union_right P hk
            rw [he] at hmem
            exact (mem_union.mp hmem).resolve_left (fun t => disjoint_left.mp d t hk)
          · intro hu
            have hmem := mem_union_right P hu
            rw [← he] at hmem
            exact (mem_union.mp hmem).resolve_left (fun t => disjoint_left.mp d' t hu)
        subst U
        rfl
      · intro J hj
        let P := J.filter (fun k => x ∈ S k)
        obtain ⟨hp, hr⟩ := split_explore (x := x) hj
        exact ⟨⟨P, J \ P⟩, mem_sigma.mpr ⟨hp, hr⟩, union_sdiff_of_subset (filter_subset _ _)⟩
      · intro z hz
        exact (prod_union (f := w)
          (join_explore hx (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).2.1).symm

/-- Local input for list enumeration. One factor of 2 per site can be
spent here while keeping a second factor for component deletion. -/
structure Bound (S : κ → Finset ι) (L : Finset κ) (w : κ → ℝ) : Prop where
  nonempty : ∀ k ∈ L, (S k).Nonempty
  nn : ∀ k ∈ L, 0 ≤ w k
  row : ∀ x, (∑ k ∈ L with x ∈ S k, w k * 2 ^ (S k).card) ≤ 1/4

variable {w : κ → ℝ}

omit [DecidableEq κ] in
theorem incident_product (b : Bound S L w) (A : Finset ι) (x : ι) :
    ∏ k ∈ atSite S L A x, (1 + w k * 2 ^ (S k).card) ≤ (3/2 : ℝ) := by
  let W := fun k => w k * (2 : ℝ) ^ (S k).card
  have le : (∑ k ∈ atSite S L A x, W k) ≤ 1/4 := by
    have hs : atSite S L A x ⊆ L.filter (fun k => x ∈ S k) := by
      intro k hk
      have h := mem_filter.mp hk
      exact mem_filter.mpr ⟨h.1, h.2.1⟩
    refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans (b.row x)
    intro k hk _
    exact mul_nonneg (b.nn k (mem_filter.mp hk).1) (by positivity)
  calc
    _ ≤ ∏ k ∈ atSite S L A x, Real.exp (W k) := by
      apply prod_le_prod
      · intro k hk
        exact add_nonneg zero_le_one (mul_nonneg (b.nn k (mem_filter.mp hk).1) (by positivity))
      · intro k _
        simpa only [add_comm (W k)] using Real.add_one_le_exp (W k)
    _ ≤ Real.exp (1/4) := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr le
    _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)

omit [DecidableEq κ] in
private theorem boundary_card (T : Finset ι) (x : ι) (S : κ → Finset ι) (P : Finset κ) :
    ((T ∪ sites S P).erase x).card ≤ (T.erase x).card + ∑ k ∈ P, (S k).card := by
  rw [erase_union_distrib]
  exact (card_union_le _ _).trans
    (Nat.add_le_add_left ((card_le_card (erase_subset _ _)).trans card_biUnion_le) _)

/-- Sum of all collections reachable from the initial frontier. The
exponent counts only the frontier, regardless of the ambient box. -/
theorem frontier (b : Bound S L w) (ha : T ⊆ A) :
    ∑ J ∈ explore S L A T, ∏ k ∈ J, w k ≤ (3/2 : ℝ)^T.card := by
  induction A using Finset.strongInductionOn generalizing T with
  | _ A ih =>
    rcases T.eq_empty_or_nonempty with hT | ⟨x,hx⟩
    · subst T
      simp [empty_frontier b.nonempty]
    rw [explore_sum w hx]
    let c := (3/2 : ℝ) ^ (T.erase x).card
    calc
      _ ≤ ∑ P ∈ (atSite S L A x).powerset,
            (∏ k ∈ P, (w k * 2 ^ (S k).card)) * c := by
        apply sum_le_sum
        intro P hp
        have hin := incident_iff.mp hp
        have r := ih _ (erase_ssubset (ha hx))
          (erase_subset_erase x (union_subset ha hin.2.1))
        have card :
            (3/2 : ℝ) ^ ((T ∪ sites S P).erase x).card ≤
            c * ∏ k ∈ P, (2 : ℝ) ^ (S k).card := by
          rw [prod_pow_eq_pow_sum]
          refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
            (boundary_card T x S P)).trans ?_
          rw [pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)/2 ≤ 2) _) (by positivity)
        have nn : 0 ≤ ∏ k ∈ P, w k := prod_nonneg (fun k hk => b.nn k (hin.1 hk))
        refine (mul_le_mul_of_nonneg_left (r.trans card) nn).trans_eq ?_
        rw [prod_mul_distrib]
        ring
      _ = (∏ k ∈ atSite S L A x, (1 + w k * 2 ^ (S k).card)) * c := by
        rw [prod_one_add, sum_mul]
      _ ≤ (3/2 : ℝ) * c :=
        mul_le_mul_of_nonneg_right (incident_product b A x) (by unfold c; positivity)
      _ = _ := by
        rw [← card_erase_add_one hx, pow_succ, mul_comm]

/-- The empty family is the constant term one. -/
theorem connected (b : Bound S L w) (hx : x ∈ A) :
    ∑ J ∈ (explore S L A {x}).erase ∅, ∏ k ∈ J, w k ≤ 1/2 := by
  have h := frontier b (singleton_subset_iff.mpr hx)
  rw [sum_erase_eq_sub (empty_mem S L A {x}), prod_empty]
  rw [card_singleton, pow_one] at h
  linarith

/-- All families contained in the allowed indices, including the empty one. -/
def families (S : κ → Finset ι) (L : Finset κ) (A : Finset ι) : Finset (Finset κ) :=
  L.powerset.filter (fun J => sites S J ⊆ A)

omit [DecidableEq κ] in
theorem mem_families : J ∈ families S L A ↔ J ⊆ L ∧ sites S J ⊆ A := by
  simp only [families, mem_filter, mem_powerset]

omit [DecidableEq κ] in
theorem families_mono (S : κ → Finset ι) (L : Finset κ) (h : B ⊆ A) :
    families S L B ⊆ families S L A := by
  intro J hJ
  obtain ⟨hl,hb⟩ := mem_families.mp hJ
  exact mem_families.mpr ⟨hl, hb.trans h⟩

open scoped Classical in
/-- Minimal closed set of sites containing x in the family J. -/
noncomputable def hull (S : κ → Finset ι) (J : Finset κ) (x : ι) : Finset ι :=
  (insert x (sites S J)).filter (fun i => ∀ B, x ∈ B → Closed S J B → i ∈ B)

omit [DecidableEq κ] in
theorem hull_base (S : κ → Finset ι) (J : Finset κ) (x : ι) : x ∈ hull S J x := by
  classical
  exact mem_filter.mpr ⟨mem_insert_self _ _, fun _ hx _ => hx⟩

omit [DecidableEq κ] in
theorem hull_le (hx : x ∈ B) (hc : Closed S J B) : hull S J x ⊆ B := by
  classical
  intro i hi
  exact (mem_filter.mp hi).2 B hx hc

omit [DecidableEq κ] in
theorem hull_closed (S : κ → Finset ι) (J : Finset κ) (x : ι) :
    Closed S J (hull S J x) := by
  classical
  intro k hk i hki hi j hkj
  refine mem_filter.mpr ⟨mem_insert_of_mem (term_sub S hk hkj), ?_⟩
  intro B hx hc
  exact hc k hk i hki (hull_le hx hc hi) hkj

noncomputable def root (S : κ → Finset ι) (J : Finset κ) (x : ι) : Finset κ :=
  J.filter (fun k => S k ⊆ hull S J x)

omit [DecidableEq κ] in
theorem root_reached (S : κ → Finset ι) (J : Finset κ) (x : ι) :
    Reached S (root S J x) {x} := by
  intro B hB cl
  have hc : Closed S J (B ∩ hull S J x) := by
    intro k hk i hki hi j hkj
    obtain ⟨hb,hr⟩ := mem_inter.mp hi
    have sub := hull_closed S J x k hk i hki hr
    exact mem_inter.mpr ⟨cl k (mem_filter.mpr ⟨hk, sub⟩) i hki hb hkj, sub hkj⟩
  have hmin := hull_le (mem_inter.mpr ⟨singleton_subset_iff.mp hB, hull_base S J x⟩) hc
  intro i hi
  obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
  exact (mem_inter.mp (hmin ((mem_filter.mp hk).2 hki))).1

theorem factor_family (h : J ∈ families S L A) (x : ι) :
    root S J x ∈ explore S L A {x} ∧
    J \ root S J x ∈ families S L (A.erase x \ sites S (root S J x)) := by
  obtain ⟨hl, ha⟩ := mem_families.mp h
  have hr : root S J x ⊆ J := filter_subset _ _
  refine ⟨mem_explore.mpr ⟨hr.trans hl, (sites_mono _ hr).trans ha,
    root_reached S J x⟩, mem_families.mpr ⟨sdiff_subset.trans hl, ?_⟩⟩
  intro i hi
  obtain ⟨k, hk, hki⟩ := mem_sites.mp hi
  obtain ⟨hkj, hkn⟩ := mem_sdiff.mp hk
  have hn : i ∉ hull S J x := fun hm =>
    hkn (mem_filter.mpr ⟨hkj, hull_closed _ _ _ k hkj i hki hm⟩)
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hn (e.symm ▸ hull_base S J x),
    ha (term_sub S hkj hki)⟩, ?_⟩
  intro hi
  obtain ⟨u, hu, hui⟩ := mem_sites.mp hi
  exact hn ((mem_filter.mp hu).2 hui)

theorem recover_root (hn : ∀ k ∈ L, (S k).Nonempty)
    (hp : P ∈ explore S L A {x})
    (hk : K ∈ families S L (A.erase x \ sites S P)) :
    P ∪ K ∈ families S L A ∧ root S (P ∪ K) x = P ∧
    Disjoint (sites S P) (sites S K) ∧ Disjoint P K := by
  obtain ⟨hpl,hpa,reach⟩ := mem_explore.mp hp
  obtain ⟨hkl,hka⟩ := mem_families.mp hk
  have out : ∀ i ∈ sites S K, i ∉ insert x (sites S P) := by
    intro i hi
    have h := mem_sdiff.mp (hka hi)
    exact fun h' => (mem_insert.mp h').elim (mem_erase.mp h.1).1 h.2
  have d : Disjoint (sites S P) (sites S K) := disjoint_left.mpr
    (fun {_} hi hj => out _ hj (mem_insert_of_mem hi))
  have small : hull S (P ∪ K) x ⊆ insert x (sites S P) := by
    refine hull_le (mem_insert_self _ _) ?_
    intro k h i hki hi
    rcases mem_union.mp h with h | h
    · exact (term_sub S h).trans (subset_insert _ _)
    · exact (out i (term_sub S h hki) hi).elim
  have big : sites S P ⊆ hull S (P ∪ K) x := by
    refine reach _ (singleton_subset_iff.mpr (hull_base S _ x)) ?_
    intro k h
    exact hull_closed S (P ∪ K) x k (mem_union_left _ h)
  refine ⟨mem_families.mpr ⟨union_subset hpl hkl, ?_⟩, ?_, d, ?_⟩
  · rw [sites_union]
    exact union_subset hpa ((hka.trans sdiff_subset).trans (erase_subset _ _))
  · ext k
    constructor
    · intro hm
      obtain ⟨hu, hs⟩ := mem_filter.mp hm
      apply (mem_union.mp hu).resolve_right
      intro h
      obtain ⟨i, hi⟩ := hn k (hkl h)
      exact out i (term_sub S h hi) (small (hs hi))
    · intro h
      exact mem_filter.mpr ⟨mem_union_left _ h, (term_sub S h).trans big⟩
  · apply disjoint_left.mpr
    intro k hk h
    obtain ⟨i, hi⟩ := hn k (hpl hk)
    exact disjoint_left.mp d (term_sub S hk hi) (term_sub S h hi)

variable {R : Type*} [NormedCommRing R] {a : Finset κ → R}

open scoped Ring

/-- Sum of exact integrated amplitudes. The label set is finite during
this calculation. -/
noncomputable def Z (S : κ → Finset ι) (L : Finset κ) (a : Finset κ → R)
    (A : Finset ι) := ∑ J ∈ families S L A, a J

/-- For lists from a product measure this follows from disjoint dependence
and the convention that two lists at the same owner have zero amplitude. -/
def Factors (S : κ → Finset ι) (L : Finset κ) (a : Finset κ → R) : Prop :=
  ∀ P ⊆ L, ∀ K ⊆ L, Disjoint (sites S P) (sites S K) → a (P ∪ K) = a P * a K

theorem partition (hn : ∀ k ∈ L, (S k).Nonempty) (ind : Factors S L a)
    (A : Finset ι) (x : ι) :
    (∑ P ∈ explore S L A {x}, a P * Z S L a (A.erase x \ sites S P)) = Z S L a A := by
  let g (P : Finset κ) := families S L (A.erase x \ sites S P)
  let f (z : Σ _ : Finset κ, Finset κ) := a z.1 * a z.2
  calc
    _ = ∑ z ∈ (explore S L A {x}).sigma g, f z := by
      rw [sum_sigma]
      simp only [g, f, Z, mul_sum]
    _ = _ := by
      unfold Z
      apply sum_bij (fun z _ => z.1 ∪ z.2)
      · intro z hz
        exact (recover_root hn (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).1
      · rintro ⟨P, K⟩ h ⟨Q, U⟩ h' he
        change P ∪ K = Q ∪ U at he
        obtain ⟨_, r, _, d⟩ := recover_root hn (mem_sigma.mp h).1 (mem_sigma.mp h).2
        obtain ⟨_, r', _, d'⟩ := recover_root hn (mem_sigma.mp h').1 (mem_sigma.mp h').2
        have pq : P = Q := r.symm.trans ((congrArg (fun J => root S J x) he).trans r')
        subst Q
        have ku : K = U := (union_sdiff_cancel_left d).symm.trans
          ((congrArg (fun X => X \ P) he).trans (union_sdiff_cancel_left d'))
        subst U
        rfl
      · intro J hj
        exact ⟨⟨root S J x, J \ root S J x⟩, mem_sigma.mpr (factor_family hj x),
          union_sdiff_of_subset (filter_subset _ _)⟩
      · intro z hz
        obtain ⟨hp, hk⟩ := mem_sigma.mp hz
        exact (ind z.1 (mem_explore.mp hp).1 z.2 (mem_families.mp hk).1
          (recover_root hn hp hk).2.2.1).symm

theorem exact_deletion (hn : ∀ k ∈ L, (S k).Nonempty)
    (ind : Factors S L a) (one : a ∅ = 1) (A : Finset ι) (x : ι) :
    (∑ P ∈ (explore S L A {x}).erase ∅, a P * Z S L a (A.erase x \ sites S P)) =
    Z S L a A - Z S L a (A.erase x) := by
  rw [sum_erase_eq_sub (empty_mem S L A {x}), partition hn ind]
  simp [one]

/-- A finite list of hypotheses on the integrated amplitudes before
any sums over connected components. ε can be the high power saving. -/
structure Inputs (S : κ → Finset ι) (L : Finset κ) (w : κ → ℝ)
    (a : Finset κ → R) (ε : ℝ) : Prop where
  nonempty : ∀ k ∈ L, (S k).Nonempty
  nn : ∀ k ∈ L, 0 ≤ w k
  row : ∀ x, (∑ k ∈ L with x ∈ S k, w k * 4 ^ (S k).card) ≤ 1/4
  one : a ∅ = 1
  factors : Factors S L a
  lower : 0 ≤ ε
  upper : ε ≤ 1
  major : ∀ J ⊆ L, J ≠ ∅ → ‖a J‖ ≤ ε * ∏ k ∈ J, w k

variable {ε : ℝ}

theorem component_sum (h : Inputs S L w a ε) (hx : x ∈ A) :
    ∑ P ∈ (explore S L A {x}).erase ∅, ‖a P‖ * 2 ^ (sites S P).card ≤ ε/2 := by
  let u := fun k => w k * (2 : ℝ) ^ (S k).card
  have b : Bound S L u := by
    refine ⟨h.nonempty, fun k hk => mul_nonneg (h.nn k hk) (by positivity), ?_⟩
    intro x
    have e (k : κ) : u k * 2 ^ (S k).card = w k * 4 ^ (S k).card := by
      unfold u
      rw [mul_assoc, ← mul_pow]
      norm_num
    simp_rw [e]
    exact h.row x
  calc
    _ ≤ ∑ P ∈ (explore S L A {x}).erase ∅, ε * ∏ k ∈ P, u k := by
      apply sum_le_sum
      intro P hp
      obtain ⟨hne, hp'⟩ := mem_erase.mp hp
      have pl := (mem_explore.mp hp').1
      have hc : (sites S P).card ≤ ∑ k ∈ P, (S k).card := card_biUnion_le
      have nn := prod_nonneg (s := P) (fun k hk => h.nn k (pl hk))
      simp only [u, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc]
      exact mul_le_mul (h.major P pl hne) (pow_le_pow_right₀ (by norm_num) hc)
        (by positivity) (mul_nonneg h.lower nn)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (connected b hx) h.lower).trans_eq (by ring)

theorem initial (h : Inputs S L w a ε) : Z S L a ∅ = 1 := by
  have e : families S L ∅ = {∅} := by
    ext J
    rw [mem_families, mem_singleton]
    constructor
    · rintro ⟨hl,ha⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨i, hi⟩ := h.nonempty k (hl hk)
      exact notMem_empty i (ha (term_sub S hk hi))
    · intro hj
      simp [hj]
  simp [Z, e, h.one]

noncomputable def deletion (h : Inputs S L w a ε) :
    YMCS.Deletion.Data ι (Finset κ) R where
  Z := Z S L a
  S := sites S
  a := fun A x P => if P ∈ (explore S L A {x}).erase ∅ then a P else 0
  δ := ε/2
  small := by linarith [h.upper]
  empty := initial h
  step := by
    intro A x _
    let F := (explore S L A {x}).erase ∅
    let f := fun P => (if P ∈ F then a P else 0) * Z S L a (A.erase x \ sites S P)
    have eq : (∑ P ∈ F, f P) = Z S L a A - Z S L a (A.erase x) := by
      refine (sum_congr rfl ?_).trans (exact_deletion h.nonempty h.factors h.one A x)
      intro P hp
      exact congrArg (· * _) (if_pos hp)
    rw [← eq]
    exact hasSum_sum_of_ne_finset_zero (f := f) (fun P hp => by simp [f, hp])
  row := by
    intro A x hx
    let F := (explore S L A {x}).erase ∅
    let f := fun P => ‖if P ∈ F then a P else 0‖ * 2 ^ (sites S P).card
    refine ⟨∑ P ∈ F, f P, ?_, ?_⟩
    · refine le_trans (sum_le_sum ?_) (component_sum h hx)
      intro P hp
      exact le_of_eq (by simp [f, hp])
    · exact hasSum_sum_of_ne_finset_zero (f := f) (fun P hp => by simp [f, hp])

/-- No component bound or nonvanishing hypothesis. The constant on the
right is the gain supplied by a single nonempty integrated family. -/
theorem list_log [NormOneClass R] [CompleteSpace R]
    (h : Inputs S L w a ε) (hx : x ∈ A) :
    let z := Z S L a A * (Z S L a (A.erase x))⁻¹ʳ - 1
    IsUnit (Z S L a A) ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ ε := by
  obtain ⟨unit, hs, b⟩ := YMCS.Deletion.rooted_log (deletion h) hx
  exact ⟨unit, hs, b.trans_eq (show 2 * (ε/2) = ε by ring)⟩

end YMCS.Activities
