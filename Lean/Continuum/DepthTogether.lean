import DepthChain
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

variable {x x' : ℕ → F → G} {y y' : ℕ → E → F} {z z' : ℕ → E → G}

/-- Smooth pairs whose derivatives have common limits at all orders. -/
structure Together (y y' : ℕ → E → F) : Prop where
  fst : SmoothAtZero y
  snd : SmoothAtZero y'
  jets : ∀ n, Below n y y'

lemma Together.congr {w w' : ℕ → E → F} (a : Together y y')
    (r : ∀ i, y i =ᶠ[𝓝 0] w i) (s : ∀ i, y' i =ᶠ[𝓝 0] w' i) : Together w w' := by
  refine ⟨fun i => (a.fst i).congr_of_eventuallyEq (r i).symm,
    fun i => (a.snd i).congr_of_eventuallyEq (s i).symm,?_⟩
  intro n k h v
  exact (a.jets n k h v).congr (fun i => DFunLike.congr_fun (d_agree (r i) k) v)
    (fun i => DFunLike.congr_fun (d_agree (s i) k) v)

lemma Together.same {f : E → F} (a : ContDiffAt ℝ ω f 0) :
    Together (fun _ => f) (fun _ => f) :=
  ⟨fun _ => a,fun _ => a,fun _ _ _ _ => Joint.const _⟩

lemma Together.prod (a : Together y y') (b : Together z z') :
    Together (fun i t => (y i t,z i t)) (fun i t => (y' i t,z' i t)) := by
  have h {n : ℕ} {f : E → F} {g : E → G} (p : ContDiffAt ℝ ω f 0) (q : ContDiffAt ℝ ω g 0)
      (v : Fin n → E) :
      (dAt n f v,dAt n g v) = dAt n (fun t => (f t,g t)) v := by
    have u := p.prodMk q
    exact Prod.ext (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left
        u (i := n) (by simp)) v)
      (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left
        u (i := n) (by simp)) v)
  refine ⟨fun i => (a.fst i).prodMk (b.fst i),fun i => (a.snd i).prodMk (b.snd i),?_⟩
  exact fun n k l v => ((a.jets n k l v).prod (b.jets n k l v)).congr
    (fun i => h (a.fst i) (b.fst i) v) (fun i => h (a.snd i) (b.snd i) v)

lemma d_outer {f : F → G} {g : E → F} (a : ContDiffAt ℝ ω f (g 0))
    (b : ContDiffAt ℝ ω g 0) (v : Fin (n+1) → E) :
    dAt (n+1) (f ∘ g) v =
      dAt n (act (D₁ f ∘ g) (slope g (v (Fin.last n)))) (Fin.init v) := by
  rw [d_next (a.comp 0 b)]
  exact DFunLike.congr_fun (d_agree (comp_along b a _) n) _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma Together.comp (a : Together x x') (b : Together y y') (e : Origin y) (f : Origin y') :
    Together (fun i => x i ∘ y i) (fun i => x' i ∘ y' i) :=
  ⟨smooth_comp a.fst b.fst e,smooth_comp a.snd b.snd f,
    fun n => Below.comp a.fst b.fst a.snd b.snd e f (a.jets n) (b.jets n)⟩

lemma Together.deriv (a : Together y y') :
    Together (fun i => D₁ (y i)) (fun i => D₁ (y' i)) :=
  ⟨smooth_d a.fst,smooth_d a.snd,fun n => (a.jets (n+1)).derivative⟩

omit [FiniteDimensional ℝ E] in
lemma Together.postAt (a : Together y y') {v : F}
    (r : Tendsto (fun i => y i 0) atTop (𝓝 v)) (s : Tendsto (fun i => y' i 0) atTop (𝓝 v))
    {f : F → G} (b : ContDiffAt ℝ ω f v)
    (l : ∀ i, ContDiffAt ℝ ω f (y i 0)) (m : ∀ i, ContDiffAt ℝ ω f (y' i 0)) :
    Together (fun i => f ∘ y i) (fun i => f ∘ y' i) := by
  refine ⟨fun i => (l i).comp 0 (a.fst i),fun i => (m i).comp 0 (a.snd i),?_⟩
  intro n
  induction n generalizing G with
  | zero => intro k h; omega
  | succ n ih =>
    intro k h w
    cases k with
    | zero =>
      simp only [dAt,iteratedFDeriv_zero_apply,Function.comp_apply]
      exact ⟨_,b.continuousAt.tendsto.comp r,b.continuousAt.tendsto.comp s⟩
    | succ k =>
      let u := w (Fin.last k)
      have e := ih (reg b) (fun i => reg (l i)) (fun i => reg (m i))
      have j := Below.act (fun i => (reg (l i)).comp 0 (a.fst i)) (smooth_slope a.fst u)
        (fun i => (reg (m i)).comp 0 (a.snd i)) (smooth_slope a.snd u) e
        ((a.jets (n+1)).fixed a.fst a.snd u)
      exact (j k (by omega) (Fin.init w)).congr (fun i => (d_outer (l i) (a.fst i) w).symm)
        (fun i => (d_outer (m i) (a.snd i) w).symm)

omit [FiniteDimensional ℝ E] in
lemma Together.post (a : Together y y') {f : F → G} (b : ContDiff ℝ ω f) :
    Together (fun i => f ∘ y i) (fun i => f ∘ y' i) := by
  obtain ⟨_,r,s⟩ := (a.jets 1).base (by simp)
  exact a.postAt r s b.contDiffAt (fun _ => b.contDiffAt) (fun _ => b.contDiffAt)
end YMCS.Variation.Depth
end
