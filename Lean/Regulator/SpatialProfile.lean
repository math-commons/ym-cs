import MixedPrice
/-! Exponential estimates with all parameters (including the volume
and the number of integrations) in one index. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}

def Tight (A : ∀ i, Set (X i)) (f : I → ℝ) : Prop :=
  ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ i, |f i| ≤ K * exp (-r * diam (A i))

lemma Tight.pull (a : Tight A f) (w : J → I) :
    Tight (fun j => A (w j)) (fun j => f (w j)) := by
  obtain ⟨r,K,d,k,b⟩ := a
  exact ⟨r,K,d,k,fun j => b (w j)⟩

section
variable [∀ i, Finite (X i)]
lemma Tight.mono (a : Tight A f) (p : ∀ i, |g i| ≤ |f i|) (q : ∀ i, B i ⊆ A i) :
    Tight B g := by
  obtain ⟨r,K,d,k,b⟩ := a
  exact ⟨r,K,d,k,fun i => (p i).trans ((b i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (diam_mono (q i) (Set.toFinite _).isBounded)
    (neg_nonpos.mpr d.le))) k))⟩

lemma Tight.shrink (a : Tight A f) (q : ∀ i, B i ⊆ A i) : Tight B f :=
  a.mono (fun _ => le_rfl) q

end

lemma Tight.by_eq (a : Tight A f) (q : ∀ i, g i = f i) : Tight A g := by
  rw [funext q]; exact a

lemma Tight.slow (a : Tight A f) (d : 0 < s) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ s ∧ 0 ≤ K ∧ ∀ i, |f i| ≤ K * exp (-r * diam (A i)) := by
  obtain ⟨r,K,e,k,b⟩ := a
  exact ⟨min r s,K,lt_min e d,min_le_right _ _,k,fun i => (b i).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) diam_nonneg)) k)⟩

lemma Tight.add (a : Tight A f) (b : Tight A g) : Tight A (fun i => f i + g i) := by
  obtain ⟨s,L,d,l,q⟩ := b
  obtain ⟨r,K,e,h,k,p⟩ := a.slow d
  refine ⟨r,K+L,e,by positivity,fun i => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (p i) ((q i).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg h) diam_nonneg)) l)))

lemma Tight.scale (a : Tight A f) (x : ℝ) : Tight A (fun i => x * f i) := by
  obtain ⟨r,K,d,k,p⟩ := a
  refine ⟨r,|x| * K,d,by positivity,fun i => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p i) (abs_nonneg _)

lemma Tight.neg (a : Tight A f) : Tight A (fun i => -f i) := by
  simpa only [neg_one_mul] using a.scale (-1)

lemma Tight.sub (a : Tight A f) (b : Tight A g) : Tight A (fun i => f i - g i) :=
  a.add b.neg

variable [∀ i, Finite (X i)]

omit [∀ i, Finite (X i)] in
lemma Tight.join (a : Tight A f) (b : Tight B g)
    (u : ∀ i, (A i ∩ B i).Nonempty) :
    Tight (fun i => A i ∪ B i) (fun i => f i * g i) := by
  obtain ⟨s,L,d,l,q⟩ := b
  obtain ⟨r,K,e,h,k,p⟩ := a.slow d
  refine ⟨r,K*L,e,by positivity,fun i => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (p i) (q i) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonpos_left (diam_union' (u i)) (neg_nonpos.mpr e.le))
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (neg_le_neg h) diam_nonneg)

lemma Tight.merge (a : Tight A f) (b : Tight B g)
    (u : ∀ i, (A i ∩ B i).Nonempty) (v : ∀ i, C i ⊆ A i ∪ B i) :
    Tight C (fun i => f i * g i) := (a.join b u).shrink v

omit [∀ i, Finite (X i)] in
lemma Tight.shift (a : Tight A f) {R : ℝ} (u : ∀ i, diam (B i) ≤ diam (A i) + R) :
    Tight B f := by
  obtain ⟨r,K,d,k,p⟩ := a
  refine ⟨r,K*exp (r*R),d,by positivity,fun i => (p i).trans ?_⟩
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ k
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (u i) d.le])

end YMCS.Variation
end
