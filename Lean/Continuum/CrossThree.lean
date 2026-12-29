import CrossTwins

/-!
# A mean-free observable at every order

Anchor one leg with a third independent configuration. The other
differences share a second configuration. The leading term is the
centered moment with coefficient one, and every remaining term is
a product of two lower moments. This works at odd orders too.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {n : ℕ} {k : ℤ} {δ : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)}

def basic (P : Fin n → Label) (o : Observation 1 n) (j : Fin n) :=
  baseY (o.node j) (P j)

def signal (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (j : Fin n) :=
  localQ o.grid.a (beta 1 o.grid.a) k (P j) (o.node j)

lemma signal_cont (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (j : Fin n) :
    Continuous (signal k P o j) := ((Y_continuous ..).sub continuous_const).div_const _

lemma signal_null (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (j : Fin n) :
    expectation (beta 1 o.grid.a) k (signal k P o j) = 0 := by
  rw [signal,← LeafTest.curvature_eq]
  exact mean_zero (beta_pos o.grid).le k ((LeafTest.curvature ..).cont _)

def blockRead (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (S : Finset (Fin n)) :=
  piece (beta 1 o.grid.a) k (signal k P o) S

lemma block_empty (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    blockRead k P o ∅ = 1 := by
  simp [blockRead,piece,normalized (beta_pos o.grid).le]

lemma block_univ (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    blockRead k P o univ = localRead k P o := rfl

lemma block_project (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (S : Finset (Fin n)) :
    blockRead k P o S = localRead k (P ∘ Marked.slots S) (subObs o (Marked.slots S)) := by
  apply congrArg (expectation (beta 1 o.grid.a) k)
  exact funext fun U => slots_prod S (fun i => signal k P o i U)

/-- U is common to all insertions. V is used only at i. W is used
at all remaining sites. The factors of the density are unnormalized. -/
def threeIntegral (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n) :=
  let β := beta 1 o.grid.a
  weighted β k (fun U =>
    weighted β k (fun V => basic P o i U - basic P o i V) *
    weighted β k (fun W => ∏ j ∈ univ.erase i, (basic P o j U - basic P o j W)))

def threeRead (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n) :=
  threeIntegral k P i o /
    (Z o.grid.sides (beta 1 o.grid.a) k ^ 3 * ((o.grid.a:ℂ)^4 / 4)^n)

lemma first_leg (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n)
    (U : Field o.grid.sides) :
    weighted (beta 1 o.grid.a) k (fun V => basic P o i U - basic P o i V) =
      Z o.grid.sides (beta 1 o.grid.a) k * (((o.grid.a:ℂ)^4 / 4) * signal k P o i U) := by
  have h (V) : basic P o i U - basic P o i V =
      ((o.grid.a:ℂ)^4/4) * (signal k P o i U - signal k P o i V) :=
    bare_sub o.grid k (P i) (o.node i) U V
  simp only [weighted_eq (beta_pos o.grid).le,h,expect_factor,
    ← lin_sub _ _ continuous_const (signal_cont k P o i),signal_null,
    normalized (beta_pos o.grid).le,sub_zero]

lemma other_legs (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n)
    (U : Field o.grid.sides) :
    weighted (beta 1 o.grid.a) k (fun W => ∏ j ∈ univ.erase i, (basic P o j U - basic P o j W)) =
      Z o.grid.sides (beta 1 o.grid.a) k * (((o.grid.a:ℂ)^4 / 4)^(n-1) *
      expectation (beta 1 o.grid.a) k (fun W =>
        ∏ j ∈ univ.erase i, (signal k P o j U - signal k P o j W))) := by
  have h (j V) : basic P o j U - basic P o j V =
      ((o.grid.a:ℂ)^4/4) * (signal k P o j U - signal k P o j V) :=
    bare_sub o.grid k (P j) (o.node j) U V
  simp only [weighted_eq (beta_pos o.grid).le,h,prod_mul_distrib,prod_const,card_erase_of_mem
    (mem_univ i),card_univ,Fintype.card_fin,expect_factor]

theorem three_eq (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n) :
    threeRead k P i o =
      expectation (beta 1 o.grid.a) k (fun U => signal k P o i U *
        expectation (beta 1 o.grid.a) k (fun W =>
          ∏ j ∈ univ.erase i, (signal k P o j U - signal k P o j W))) := by
  let c := (o.grid.a:ℂ)^4 / 4
  let Z₀ := Z o.grid.sides (beta 1 o.grid.a) k
  have u : Z₀ ≠ 0 := partition_ne (beta_pos o.grid).le k _
  have z : c ≠ 0 := by unfold c; have := o.grid.pos; positivity
  have y (a b : ℂ) : Z₀ * (c*a) * (Z₀ * (c^(n-1)*b)) = Z₀^2*c^n*(a*b) := by
    rw [show c^n = c*c^(n-1) by rw [← pow_succ',Nat.sub_add_cancel (Fin.pos i)]]
    ring
  rw [threeRead,div_eq_iff (mul_ne_zero (pow_ne_zero 3 u) (pow_ne_zero n z))]
  unfold threeIntegral
  simp only [first_leg,other_legs]
  rw [weighted_eq (beta_pos o.grid).le]
  simp only [c,Z₀] at y
  simp only [y,expect_factor]
  ring


def properBlocks (i : Fin n) := (univ.erase i).powerset.erase ∅

def lowerTerms (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n) :=
  ∑ S ∈ properBlocks i, (-1:ℂ)^S.card * blockRead k P o S * blockRead k P o (univ \ S)

lemma block_tail (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n)
    {S : Finset (Fin n)} (u : S ⊆ univ.erase i) :
    expectation (beta 1 o.grid.a) k (fun U =>
      signal k P o i U * ∏ j ∈ univ.erase i \ S, signal k P o j U) =
      blockRead k P o (univ \ S) := by
  have z : i ∉ S := fun h => notMem_erase _ _ (u h)
  have q : univ \ S = insert i (univ.erase i \ S) := by
    ext j
    by_cases h : j = i
    · subst j; simp [z]
    simp [h]
  rw [q]
  apply congrArg (expectation (beta 1 o.grid.a) k)
  funext U
  rw [prod_insert (by simp)]

/-- Exact triangular relation. Every summand in lowerTerms contains
two proper subproducts. -/
theorem three_triangular (k : ℤ) (P : Fin n → Label) (i : Fin n) (o : Observation 1 n) :
    threeRead k P i o = localRead k P o + lowerTerms k P i o := by
  let F := fun S => (-1:ℂ)^S.card * blockRead k P o S * blockRead k P o (univ \ S)
  have z : ∅ ∈ (univ.erase i).powerset := mem_powerset.mpr (empty_subset _)
  rw [three_eq,twin_expand _ _ (signal_cont k P o) (signal_cont k P o i)]
  refine Eq.trans (b:=∑ S ∈ (univ.erase i).powerset, F S) ?_ ?_
  · exact sum_congr rfl fun S v => congrArg _ (block_tail k P i o (mem_powerset.mp v))
  rw [← add_sum_erase _ F z]
  have a : F ∅ = localRead k P o := by simp [F,block_empty,block_univ]
  rw [a]
  rfl

lemma proper_smaller {i : Fin n} {S : Finset (Fin n)} (s : S ∈ properBlocks i) :
    Fintype.card S < n ∧ Fintype.card ↥(univ \ S : Finset (Fin n)) < n := by
  obtain ⟨q,u⟩ := mem_erase.mp s
  have a := card_le_card (mem_powerset.mp u)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at a
  have v := card_pos.mpr (nonempty_iff_ne_empty.mpr q)
  simp only [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

def LowerLimits (k : ℤ) (n : ℕ) :=
  ∀ m < n, ∀ P : Fin m → Label, Settles (localRead k P)

lemma block_settles (a : LowerLimits k n) (P : Fin n → Label) (S : Finset (Fin n))
    (s : Fintype.card S < n) : Settles (fun o => blockRead k P o S) := by
  simp only [block_project]
  exact (a _ s _).project _

theorem lower_settles (a : LowerLimits k n) (P : Fin n → Label) (i : Fin n) :
    Settles (lowerTerms k P i) := by
  intro X h
  have u (S : Finset (Fin n)) (s : S ∈ properBlocks i) :
      ∃ z, Tendsto (fun o => (-1:ℂ)^S.card * blockRead k P o S * blockRead k P o (univ \ S))
        (approach fieldNode X) (𝓝 z) := by
    obtain ⟨v,t⟩ := proper_smaller s
    obtain ⟨A,b⟩ := block_settles a P S v X h
    obtain ⟨B,c⟩ := block_settles a P _ t X h
    exact ⟨_,(b.const_mul _).mul c⟩
  choose! z g using u
  exact ⟨∑ S ∈ properBlocks i, z S,tendsto_finsetSum _ g⟩


def threeSample (k : ℤ) (P : Fin n → Label) (i : Fin n) (L : Period) (A : Locations n) (a : ℝ) :=
  threeRead k P i (rounded (referenceBox L a) A)

/-- Only one designated leg per order, on the same dense lists as for
the centered measurements. No closure under subtuples is required. -/
def ThreeLimits (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, ∀ t : 2 ≤ n, ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (threeSample k P ⟨0,by omega⟩ L A) (schedule δ) (𝓝 z)

lemma three_of_centered (a : SeparatedProducts k) (d : SampleLists D) (B : Set Period) (δ : ℝ) :
    ThreeLimits k δ B D := by
  intro n t P L _ l A u
  let i : Fin n := ⟨0,by omega⟩
  have h : (L,A) ∈ separated n := strict_clear l ((d n).1 u)
  obtain ⟨v,f⟩ := a n t P _ h
  have g : LowerLimits k n := fun m _ => (high_iff _).mpr a m
  obtain ⟨w,y⟩ := lower_settles g P i _ h
  have r := round_limit (X:=(L,A)) (A:=fun _ => A) l (reference_limit l) tendsto_const_nhds
  refine ⟨v+w,((f.add y).comp (r.mono_left (show schedule δ ≤ 𝓝[>] 0 from inf_le_left))).congr ?_⟩
  exact fun x => (three_triangular k P i _).symm

lemma next_order (a : SliceControl k) (b : BoxList B) (d : SampleLists D)
    (p : 0 < δ) (s : ThreeLimits k δ B D)
    (t : 2 ≤ n) (g : LowerLimits k n) (P : Fin n → Label) :
    Settles (localRead k P) := by
  let i : Fin n := ⟨0,by omega⟩
  have y (L : Period) (u : L ∈ B) (l : L ∈ sizes) (A : Locations n) (v : A ∈ D n) :
      ∃ z, Tendsto (preset k P L A) (schedule δ) (𝓝 z) := by
    obtain ⟨z,f⟩ := s n t P L u l A v
    have h : (L,A) ∈ separated n := strict_clear l ((d n).1 v)
    obtain ⟨w,q⟩ := lower_settles g P i _ h
    have r := round_limit (X:=(L,A)) (A:=fun _ => A) l (reference_limit l) tendsto_const_nhds
    refine ⟨z-w,(f.sub (q.comp (r.mono_left (show schedule δ ≤ 𝓝[>] 0 from inf_le_left)))).congr ?_⟩
    intro x
    change threeRead k P i (rounded (referenceBox L x) A) - lowerTerms k P i
      (rounded (referenceBox L x) A) = _
    rw [three_triangular,add_sub_cancel_right]
    rfl
  intro X h
  have u : ∃ᶠ A in 𝓝 X.2, A ∈ D n := mem_closure_iff_frequently.mp ((d n).2.2 X.2)
  refine dense_suffices a h P (u.mono fun A v => ?_)
  obtain ⟨z,f⟩ := discrete_enough p a (strict_clear h.1 ((d n).1 v)) (by omega) P
    ((b.2 X.1 h.1).mono fun L e => y L e.1 e.2 A v)
  exact ⟨z,f.comp (round_limit (w:=id) (X:=(X.1,A)) (A:=fun _ => A)
    h.1 tendsto_id tendsto_const_nhds)⟩

theorem centered_of_three (a : Bounds k) (b : BoxList B) (d : SampleLists D)
    (p : 0 < δ) (s : ThreeLimits k δ B D) : SeparatedProducts k := by
  apply (high_iff k).mp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P
    match n with
    | 0 => exact fun _ _ => ⟨1,tendsto_const_nhds.congr fun o => (local_empty k P o).symm⟩
    | 1 => exact fun _ _ => ⟨0,tendsto_const_nhds.congr fun o => (local_one k P o).symm⟩
    | m+2 => exact next_order ((bounds_iff_control k).mp a) b d p s (by omega) ih P

theorem mean_free_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ TwinBound k.natAbs δ ∧ ThreeLimits k.natAbs δ B D := by
  constructor
  · intro t
    exact ⟨((twin_construction k u v b d p).mp t).1,
      three_of_centered ((Orbit.centered_criterion k u v).mp t) d _ _⟩
  rintro ⟨a,s⟩
  have q : Bounds k.natAbs := (opposite_schedule_iff _ p).mp ((twin_iff_opposite _ δ).mp a)
  exact (Orbit.centered_criterion k u v).mpr (centered_of_three q b d p s)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
