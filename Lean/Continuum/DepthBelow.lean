import DepthPair

/-! Compare derivatives strictly below a given order. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n p : ℕ}

abbrev dAt (n : ℕ) (f : E → F) := iteratedFDeriv ℝ n f 0

def slope (f : E → F) (a : E) (z : E) := D₁ f z a

def Below (n : ℕ) (f g : ℕ → E → F) :=
  ∀ k, k < n → ∀ v : Fin k → E, Joint (fun i => dAt k (f i) v) (fun i => dAt k (g i) v)

def SmoothAtZero (f : ℕ → E → F) := ∀ i, ContDiffAt ℝ ω (f i) 0

lemma d_slope {f : E → F} (a : ContDiffAt ℝ ω f 0) (u : E) (v : Fin n → E) :
    dAt n (slope f u) v = dAt n (D₁ f) v u := by
  have e := (ContinuousLinearMap.apply ℝ F u).iteratedFDeriv_comp_left
    (reg a) (i := n) (by simp)
  exact DFunLike.congr_fun e v

lemma d_next {f : E → F} (a : ContDiffAt ℝ ω f 0) (v : Fin (n+1) → E) :
    dAt (n+1) f v = dAt n (slope f (v (Fin.last n))) (Fin.init v) := by
  rw [d_slope a]
  exact iteratedFDeriv_succ_apply_right _

lemma d_snoc (f : E → F) (v : Fin n → E) (w : E) :
    dAt (n+1) f (Fin.snoc v w) = dAt n (D₁ f) v w := by
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]

lemma d_agree {f g : E → F} (e : f =ᶠ[𝓝 0] g) (n : ℕ) : dAt n f = dAt n g :=
  (e.iteratedFDeriv ℝ n).self_of_nhds

variable {f g : ℕ → E → F}

lemma Below.weaken (a : Below n f g) (h : p ≤ n) : Below p f g :=
  fun k e => a k (lt_of_lt_of_le e h)

lemma Below.base (a : Below n f g) (u : 0 < n) :
    Joint (fun i => f i 0) (fun i => g i 0) := by
  simpa only [dAt,iteratedFDeriv_zero_apply] using a 0 u 0

lemma Below.derivative [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : Below (n+1) f g) : Below n (fun i => D₁ (f i)) (fun i => D₁ (g i)) := by
  intro k h v
  apply Joint.clm
  intro w
  exact (a (k+1) (by omega) (Fin.snoc v w)).congr
    (fun i => d_snoc (f i) v w) (fun i => d_snoc (g i) v w)

lemma Below.fixed (a : Below (n+1) f g) (b : SmoothAtZero f) (c : SmoothAtZero g)
    (w : E) : Below n (fun i => slope (f i) w) (fun i => slope (g i) w) := by
  intro k h v
  apply (a (k+1) (by omega) (Fin.snoc v w)).congr
  · intro i
    rw [d_snoc,d_slope (b i)]
  · intro i
    rw [d_snoc,d_slope (c i)]

lemma Below.moving [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : Below (n+1) f g) (b : SmoothAtZero f) (c : SmoothAtZero g)
    {u v : ℕ → E} (w : Joint u v) :
    Below n (fun i => slope (f i) (u i)) (fun i => slope (g i) (v i)) := by
  intro k h z
  apply ((a.derivative k h z).apply w).congr
  · exact fun i => (d_slope (b i) _ _).symm
  · exact fun i => (d_slope (c i) _ _).symm

lemma Below.eval [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : Below n f g) (e : p < n) {u v : ℕ → Fin p → E} (w : Joint u v) :
    Joint (fun i => dAt p (f i) (u i)) (fun i => dAt p (g i) (v i)) :=
  (Joint.multi (x := fun i => dAt p (f i)) (y := fun i => dAt p (g i)) (a p e)).eval w

end YMCS.Variation.Depth
end
