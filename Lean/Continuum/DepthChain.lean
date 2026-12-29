import DepthLeibniz

/-! Composition at zero with a fixed origin. Strip off the outer and
inner highest derivatives, leaving terms of strictly lower order. -/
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
variable {x x' : ℕ → F → G} {y y' : ℕ → E → F}

def Origin (y : ℕ → E → F) := ∀ i, y i 0 = 0

lemma smooth_comp (a : SmoothAtZero x) (b : SmoothAtZero y) (z : Origin y) :
    SmoothAtZero (fun i => x i ∘ y i) := fun i =>
  ContDiffAt.comp 0 (by rw [z i]; exact a i) (b i)

lemma smooth_d (a : SmoothAtZero x) : SmoothAtZero (fun i => D₁ (x i)) :=
  fun i => reg (a i)

lemma smooth_slope (a : SmoothAtZero x) (u : F) :
    SmoothAtZero (fun i => slope (x i) u) := fun i => at_fixed (a i) u

lemma d_chain {f : F → G} {g : E → F} (a : ContDiffAt ℝ ω f 0)
    (b : ContDiffAt ℝ ω g 0) (z : g 0 = 0) (v : Fin (n+1) → E) :
    dAt (n+1) (f ∘ g) v =
      dAt n (act (D₁ f ∘ g) (slope g (v (Fin.last n)))) (Fin.init v) := by
  have k : ContDiffAt ℝ ω f (g 0) := by rw [z]; exact a
  rw [d_next (k.comp 0 b)]
  exact DFunLike.congr_fun (d_agree (comp_along b k _) n) _

lemma Below.comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (a : SmoothAtZero x) (b : SmoothAtZero y) (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (z : Origin y) (z' : Origin y') (s : Below n x x') (t : Below n y y') :
    Below n (fun i => x i ∘ y i) (fun i => x' i ∘ y' i) := by
  induction n generalizing G with
  | zero => intro k h; omega
  | succ n ih =>
    intro k h v
    cases k with
    | zero =>
      simp only [dAt,iteratedFDeriv_zero_apply,Function.comp_apply,z _,z' _]
      exact s.base h
    | succ k =>
      let w := v (Fin.last k)
      have u := smooth_comp (smooth_d a) b z
      have u' := smooth_comp (smooth_d a') b' z'
      have r := ih (smooth_d a) (smooth_d a') s.derivative (t.weaken (Nat.le_succ _))
      have p := Below.act u (smooth_slope b w) u' (smooth_slope b' w) r (t.fixed b b' w)
      exact (p k (by omega) (Fin.init v)).congr (fun i => (d_chain (a i) (b i) (z i) v).symm)
        (fun i => (d_chain (a' i) (b' i) (z' i) v).symm)

def outerRest (f : F → G) (g : E → F) (v : Fin n → E) :=
  dAt n (f ∘ g) v - dAt n f (D₁ g 0 ∘ v)

def rest (f : F → G) (g : E → F) (v : Fin n → E) :=
  outerRest f g v - D₁ f 0 (dAt n g v)

lemma rest_step {f : F → G} {g : E → F} (a : ContDiffAt ℝ ω f 0)
    (b : ContDiffAt ℝ ω g 0) (z : g 0 = 0) (v : Fin (n+1) → E) :
    let w := v (Fin.last n)
    let m := Fin.init v
    rest f g v = cross (D₁ f ∘ g) (slope g w) m + outerRest (D₁ f) g m (D₁ g 0 w) := by
  dsimp only [rest,outerRest,cross]
  rw [d_chain a b z,d_next b,Function.comp_apply,z]
  have r : dAt (n+1) f (D₁ g 0 ∘ v) =
      dAt n (D₁ f) (D₁ g 0 ∘ Fin.init v) (D₁ g 0 (v (Fin.last n))) :=
    iteratedFDeriv_succ_apply_right _
  rw [r,_root_.sub_apply]
  unfold slope
  abel

end YMCS.Variation.Depth
end
