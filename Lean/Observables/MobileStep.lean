import MobileRadius

/-!
# Reflection through a slab on a moving grid

Use the exact pressure comparison on each of the two possible
auxiliary time lengths. Recenter the word by its singletons.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {R : α → ℝ}


theorem Tracking.group_control (d₀ : Tracking H R ρ) (k : ℤ) (h : X.1 ∈ sizes) (s : IsSplit X ρ)
    (o : (phases X).Nonempty) (v : Tendsto w H (approach thermalNode X.1)) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ i in H,
      ∀ F : ℝ → Input → ℂ, (∀ j ∈ phases X, Legal (R i) (w i) j (F j)) →
      ‖fittedWord k (w i) (phases X) F‖^2 ≤ (∏ j ∈ phases X, legNorm k (R i) (w i) (F j)^2 * P) * Q := by
  obtain ⟨P,Q,a,b,m⟩ := d₀.pressure k h v
  refine ⟨P,Q,a,b,?_⟩
  filter_upwards [m,d₀.fits_limit s v] with i c y F f
  obtain ⟨j,t⟩ := o
  have z := y.1 j t
  have u : 0 < lengthT (w i) - 2*blocks (R i) (w i) := by omega
  have g := legal_estimate k (beta_pos (w i)).le (identity_dim (w i).sides) (blocks_pos (R i) (w i)) u
    (show lengthT (w i) = lengthT (w i) - 2*blocks (R i) (w i) + 2*blocks (R i) (w i) by omega) y f
  exact g.trans (mul_le_mul
    (prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun _ _ => mul_le_mul_of_nonneg_left c.1 (sq_nonneg _))) c.2
      (Real.exp_pos _).le (prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) a))

lemma Tracking.port_valid (d₀ : Tracking H R ρ) (k : ℤ) (h : X.1 ∈ sizes) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) (j : ℝ) :
    ∀ᶠ u in H, Legal (R u) (w u) j (clusterPort k X (R u) P S x j u) := by
  have q := x.thermal t
  filter_upwards [q.eventually (wide_eventually h),
    (d₀.shorter h q).eventually (wide_eventually (shorter_pos h d₀.pos)),d₀.time_valid t]
    with u a b v
  change Wide (shortShape (R u) (w u)) at b
  let J := fun i => LeafTest.curvature (w u).a (beta 1 (w u).a) (P i)
  apply occupied_prod (F:=fun i => (J i).port (beta 1 (w u).a) k
    (shortShape (R u) (w u)) (x.positions X (R u) u i))
  intro i _
  have z := (v i).2
  refine ⟨(J i).port_local b _ _ (by omega),(J i).port_meas ..,(J i).port_bound ..,?_⟩
  simp only [LeafTest.port_field _ b a]
  exact ((J i).cont _).sub continuous_const

lemma Tracking.long_eq (d₀ : Tracking H R ρ) (k : ℤ) (h : X.1 ∈ sizes) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, evalGroup k w (phases X) (clusterPort k X (R u) P S x) u = borrowed k (R u) P S x u := by
  have q := x.thermal t
  filter_upwards [q.eventually (wide_eventually h),
    (d₀.shorter h q).eventually (wide_eventually (shorter_pos h d₀.pos)),d₀.time_valid t]
    with u a b v
  change Wide (shortShape (R u) (w u)) at b
  let shift := clockStep (w u).sides ((blocks (R u) (w u):ℤ)+4)
  rw [borrowed,based_move _ _ _ _ _ _ shift]
  unfold evalGroup fittedWord basedWord moment
  apply congrArg (expectation _ _)
  funext U
  unfold pullTest stringTest clusterPort
  have z : ∀ i ∈ S, phaseOf X i ∈ phases X := fun i _ => contains_phase _ _
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to z
    (fun i => (localList (w u) P i).based (beta 1 (w u).a) k (shortShape (R u) (w u))
      (x.loc u i + shift) U))
  apply prod_congr rfl
  intro j _
  unfold cluster
  apply prod_congr rfl
  intro i e
  obtain ⟨_,rfl⟩ := mem_filter.mp e
  rw [LeafTest.port_field _ b a,x.address_eq X (R u) u i (v i).1]
  rfl

def NormCap (k : ℤ) (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) :=
  ∃ M : ℝ, ∀ᶠ u in H, normRP (beta 1 (w u).a) k
    (sliceValue k h (d₀.each u) P S x false u) ≤ M

lemma Tracking.cap_borrowed (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (S : Finset (Fin n)) (t : x.Approaches H X)
    (d : ∀ T, Slice X T → NormCap k d₀ h P T x) :
    Capped H (fun i => borrowed k (R i) P S x i) := by
  let A := fun j i => clusterPort k X (R i) P S x j i
  have b (j : ℝ) : ∃ M : ℝ, ∀ᶠ i in H, Legal (R i) (w i) j (A j i) ∧
      legNorm k (R i) (w i) (A j i) ≤ M := by
    obtain ⟨M,m⟩ := d _ (by_time X S j)
    refine ⟨M,?_⟩
    filter_upwards [d₀.port_valid k h P S t j,m] with i g r
    refine ⟨g,?_⟩
    unfold legNorm A
    rw [port_on_short k h (d₀.each i)]
    exact r
  choose M m using b
  have e : ∀ᶠ i in H, ∀ j ∈ phases X, Legal (R i) (w i) j (A j i) ∧
      legNorm k (R i) (w i) (A j i) ≤ M j := by
    rw [eventually_all_finset]
    exact fun j _ => m j
  obtain ⟨B,C,f,g,v⟩ := d₀.group_control k h s u (x.thermal t)
  refine ⟨Real.sqrt ((∏ j ∈ phases X, M j^2 * B)*C),?_⟩
  filter_upwards [e,v,d₀.long_eq k h P S t] with i a c l
  rw [← l]
  apply Real.le_sqrt_of_sq_le
  refine (c (fun j => A j i) (fun j q => (a j q).1)).trans (mul_le_mul_of_nonneg_right ?_ g)
  exact prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) f)
    (fun j q => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (a j q).2 2) f)

theorem Tracking.cap_family_at (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (t : x.Approaches H X)
    (s : IsSplit X ρ)
    (d : ∀ S, Slice X S → NormCap k d₀ h P S x) :
    Capped H (fun i => localRead k P (x.obs i)) := by
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,Nat.pos_of_ne_zero e⟩⟩
  have b (T : Finset (Fin n)) := d₀.cap_borrowed h s u T t d
  have r (i : Fin n) : Capped H (fun j => renormShift k (R j) P i (w j)) := by
    obtain ⟨M,m⟩ := b {i}
    refine ⟨M,?_⟩
    filter_upwards [m] with j z
    rw [← mean_correction _ _ _ _ _ (x.loc j i),norm_neg]
    simpa only [borrowed,basedWord,moment,prod_singleton] using z
  let F := fun (T : Finset (Fin n)) j =>
    (∏ i ∈ univ \ T, renormShift k (R j) P i (w j)) * borrowed k (R j) P T x j
  have f (T : Finset (Fin n)) : Capped H (F T) :=
    cap_product (Capped.prod (univ \ T) r) (b T)
  have z : (fun j => localRead k P (x.obs j)) = fun j => ∑ T ∈ (univ : Finset (Fin n)).powerset, F T j :=
    funext fun j => exact_recenter k (R j) P x j
  rw [z]
  exact Capped.sum _ f

lemma Tracking.norm_of_joined (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (P : Fin n → Label)
    (x : Marks w n) (e : Fin m ≃ Bool × S)
    (v : Capped H (fun u => localRead k (fun i => P (e i).2.val) (joined x x h (d₀.each u) e u))) :
    NormCap k d₀ h P S x := by
  obtain ⟨C,c⟩ := v
  let b := ∏ i ∈ S, parity 2 (P i)
  refine ⟨Real.sqrt (‖b‖*C),?_⟩
  filter_upwards [c] with u a
  apply Real.sqrt_le_sqrt
  change (gram k h (d₀.each u) P S x x u).re ≤ _
  rw [gram_formula,← cross_eq k h (d₀.each u) P x x e]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

#print axioms Tracking.group_control
#print axioms Tracking.port_valid
#print axioms Tracking.long_eq
#print axioms Tracking.cap_borrowed
#print axioms Tracking.cap_family_at
#print axioms Tracking.norm_of_joined

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
