# The first coarse integral when the separation also shrinks

The [first-step theorem](PROPAGATION.md#integrating-the-first-connected-field) takes the mesh limit at each fixed separation. Here we check that one can also omit the first covariance along the varying separations used in the [subsequence argument](../../Lean/Observables/ParityProfileTheorem.lean).

The proof below is a **standalone Lean example** checked with `import YMCS`. It is outside the library inventory. The estimate compares two finite-mesh integrals. To replace a finite-mesh value with its continuum value we use the additional mesh accuracy in [`Profile.Datum`](../../Lean/Observables/ParityProfileMesh.lean).

## Uniformity before division by the separation

Use the indexing of [`Grid.First`](../../Lean/Observables/ParityFirstFamily.lean). The microscopic depth is $w+1$, and $u$ indexes the separation. With $T$ the fixed stopping coupling, put

```math
X=\ell^w,\qquad F=T\ell^{u+w},\qquad
d=\frac{L}{8v\ell^u},\qquad z=gd/4.
```

Then $zF=2X$. For fixed nonnegative integers $p,n$, allow **every** $u\le pw$. This gives $F\le TX^{p+1}$. Hence

```math
H F^{3(n+2)}e^{-czF}
\le H T^{3(n+2)}X^{3(p+1)(n+2)}e^{-2cX}
\ \longrightarrow\ 0.
```

Here $H,c$ are the constants in the [connected field bound](../../Lean/FiniteLevel/JetCarryFusion.lean). Eventually the right side is at most the mark constant $D$. This is precisely the condition in `pay_weight` for testing the connected field at parameter $z/F^{n+2}$. The threshold on $w$ can therefore be chosen independently of $u$ in this range.

## The scaled correlation

Write $Z$ for the unrestricted normalized expectation of the two original marks and $A_1$ for the unrestricted coarse expectation of the product of their conditional means. The [complex error bound](../../Lean/FiniteLevel/JetFirstCost.lean) gives $|Z-A_1|\le C_n/F^{3n+2}$ with $C_n$ evaluated at weight parameter one, since $0<z\le1$. The factor from dividing by $d$ is controlled by $gdF/8=X\ge1$. Thus `diagonal_product` gives

```math
\left|W^{\mathrm{full}}_{v\ell^u,\,\ell^{w+1}-1}
      -\frac{\mathrm{Im}\,A_1}{d}\right|
\le \frac{g C_n}{8F^{3n+1}}.
```

For a profile, write $W_u$ for its microscopic depth. By construction $W_u>u$ and the scaled finite-mesh value differs from the fixed-distance continuum value by less than $1/(u+1)$. Apply the preceding estimate at $p=1$ and $w=W_u-1$. For all sufficiently large $u$, `on_profile` gives

```math
\left|d^5P_1(d)-\frac{\mathrm{Im}\,A_1}{d}\right|
<\frac{1}{u+1}+\frac{g C_n}{8F^{3n+1}}.
```

Along any subsequence admitting a [profile limit](../../Lean/Observables/ParityProfileCompact.lean), `profile_product` proves that the scaled imaginary part of the first conditional product converges to the sum of the three limiting series. This holds for any admissible choices of the first steps.

The final theorem, `joint_limit`, constructs both families with the same blocking scheme on the same cubes. A single subsequence works for all the admissible first steps. The first coarse step and the profile may use different admissible representations. They are compared through the same unrestricted integral. These estimates leave open the sign of the conditional product and the effect of connected fields generated at scales near the separation.

## Checked example

```lean
import YMCS

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open Vacuum.Slice.Continuation
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible.Carry

variable {l v : ℕ+} {τ L g m : ℝ} {u w : ℕ}
variable {S : LadderScheme l τ 1} (r : Rule S.setup) (hL : 0 < L)

include hL in
lemma first_ratio (hg : 0 < g) (v : ℕ+) (u w : ℕ) :
    running (L:=L) (separationIndex v l u) g * firstF L g v l u w =
      2*(l.val:ℝ)^w := by
  rw [firstF,← mul_assoc,end_scale hL hg,pow_add]
  field_simp

lemma pay_weight {z F : ℝ} (hz : 0 < z) (hf : r.threshold ≤ F) (n : ℕ)
    (e : r.H * F^((n+2)*3) * Real.exp (-(r.c*(z*F))) ≤ r.D) :
    r.bond z F ≤ r.leaf (YMCS.Marked.XJ.Match.Compatible.Carry.shrink z F n) F := by
  have f := r.floor.trans_le (r.threshold_floor.trans hf)
  have b := (r.mult_bounds hf).1
  have q := units_pos (shrink_pos hz f n) f
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e q.le) (zero_le_one.trans b))
  unfold Rule.bond units YMCS.Marked.XJ.Match.Compatible.Carry.shrink
  rw [pow_mul]
  field_simp

include hL in
lemma diagonal_gain (hg : 0 < g) (hl : 2 ≤ l.val) (v : ℕ+) (p n : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ u ≤ w*p,
      let z := running (L:=L) (separationIndex v l u) g
      let F := firstF L g v l u w
      r.threshold ≤ F → r.bond z F ≤ r.leaf (YMCS.Marked.XJ.Match.Compatible.Carry.shrink z F n) F := by
  let j := (n+2)*3
  let T := stop L g v
  have ht : 0 < T := by unfold T stop; positivity
  have t := tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < l.val by exact_mod_cast (show 1 < l.val by omega))
  have a := ((polynomial ((p+1)*j) (mul_pos r.decay
    (by norm_num : (0:ℝ) < 2))).comp t).const_mul (r.H * T^j)
  rw [mul_zero] at a
  filter_upwards [a.eventually (ge_mem_nhds r.size)] with w small u e
  dsimp only
  intro hf
  apply pay_weight r (run_pos _ hL hg) hf n
  rw [first_ratio hL hg,← mul_assoc r.c]
  have b : firstF L g v l u w ≤ T*((l.val:ℝ)^w)^(p+1) := by
    rw [← pow_mul,mul_add,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by exact_mod_cast l.pos) (Nat.add_le_add_right e w)) ht.le
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (r.floor.trans_le (r.threshold_floor.trans hf)).le b j) r.H_pos.le)
    (Real.exp_pos _).le) ?_
  rw [mul_pow,← pow_mul ((l.val:ℝ)^w)]
  change r.H * (T^j * ((l.val:ℝ)^w)^((p+1)*j)) * _ ≤ _
  exact le_trans (le_of_eq (by dsimp [Function.comp_def]; ring)) small

theorem diagonal_product (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) (v : ℕ+) (p n : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ u ≤ w*p, ∀ o : First S r hL g v m u w,
      let a := separationIndex v l u
      let F := firstF L g v l u w
      |scaled a (meshIndex l (w+1)) g hL - o.product.im / distance L (fraction a)| ≤
        (g/8)*firstCost r S.rate₀ m 1 n / F^(3*n+1) := by
  filter_upwards [diagonal_gain r hL hg hl v p n] with w h u e o
  let a := separationIndex v l u
  let z := running (L:=L) a g
  let F := firstF L g v l u w
  let d := distance L (fraction a)
  have hd : 0 < d := (geom a hL).distance_pos
  have hf : r.threshold ≤ F := le_trans o.w.floor o.output.le
  have f := r.floor.trans_le (r.threshold_floor.trans hf)
  have hz : z ≤ 1 := run_small a hL hg small
  have t := o.product_error hm hz n (h u e hf)
  have q := (Complex.abs_im_le_norm _).trans t
  rw [Complex.sub_im,initial_value _ _ hL hg] at q
  have k : firstCost r S.rate₀ m z n ≤ firstCost r S.rate₀ m 1 n := by
    have b := add_pos (mul_pos (by norm_num : (0:ℝ) < 2) r.size) (Rule.back_pos (r:=r) hm)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (run_pos a hL hg).le hz 3) b.le)
  have big : 1 ≤ d*F*(g/8) := by
    have y : z*F = 2*(l.val:ℝ)^w := first_ratio hL hg v u w
    have x : 1 ≤ (l.val:ℝ)^w := one_le_pow₀ (by exact_mod_cast l.pos)
    unfold z running at y
    unfold d
    linarith only [x,y]
  dsimp only
  rw [← mul_div_cancel_left₀ (scaled _ _ _ _) hd.ne',← sub_div,abs_div,abs_of_pos hd]
  refine le_trans (div_le_div_of_nonneg_right (q.trans
    (div_le_div_of_nonneg_right k (by positivity))) hd.le) ?_
  have pos := (abs_nonneg _).trans (q.trans (div_le_div_of_nonneg_right k
    (by positivity : 0 ≤ F^(3*n+2))))
  calc
    _ ≤ firstCost r S.rate₀ m 1 n / F^(3*n+2) / d * (d*F*(g/8)) :=
      le_mul_of_one_le_right (div_nonneg pos hd.le) big
    _ = _ := by
      change _ = _ / F^(3*n+1)
      rw [show 3*n+2 = 3*n+1+1 by omega,pow_succ]
      field_simp

#print axioms diagonal_product

theorem on_profile (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) {P : YMCS.Marked.XJ.Match.Compatible.Cluster.Controls}
    (D : Profile.Run S r hL hg v P) (n : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ o : First S r hL g v m u ((D u).w-1),
      let a := separationIndex v l u
      let F := firstF L g v l u ((D u).w-1)
      |continuumOdd hL a hg - o.product.im / distance L (fraction a)| <
        Profile.tolerance u + (g/8)*firstCost r S.rate₀ m 1 n / F^(3*n+1) := by
  have deep (u : ℕ) : u ≤ (D u).w-1 := by have := (D u).large; omega
  have top := tendsto_atTop_mono deep tendsto_id
  filter_upwards [top.eventually (diagonal_product r hL hg hl small hm v 1 n)] with u h o
  have q := h u (by simpa using deep u) o
  dsimp only at q ⊢
  have e : (D u).w-1+1 = (D u).w := by have := (D u).large; omega
  have b := (D u).fine
  rw [abs_sub_comm] at b
  have c := abs_sub_le (continuumOdd hL (separationIndex v l u) hg)
    (scaled (separationIndex v l u) (meshIndex l ((D u).w-1+1)) g hL)
    (o.product.im / distance L (fraction (separationIndex v l u)))
  exact c.trans_lt (add_lt_add_of_lt_of_le (by rw [e]; exact b) q)

#print axioms on_profile

theorem profile_product (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) {P : YMCS.Marked.XJ.Match.Compatible.Cluster.Controls}
    {D : Profile.Run S r hL hg v P} {a : ℕ → ℕ} {y : Profile.Array3}
    (e : Profile.Limit D a y)
    (o : ∀ u, First S r hL g v m u ((D u).w-1)) :
    Tendsto (fun i => (o (a i)).product.im /
      distance L (fraction (separationIndex v l (a i)))) atTop (𝓝 (Profile.total y)) := by
  let F u := firstF L g v l u ((D u).w-1)
  have top : Tendsto F atTop atTop := by
    have t : Tendsto (fun u => u+((D u).w-1)) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
    have d : 0 < stop L g v := by unfold stop; positivity
    have b : 1 < (l.val:ℝ) := by exact_mod_cast (show 1 < l.val by omega)
    exact ((tendsto_pow_atTop_atTop_of_one_lt b).comp t).const_mul_atTop d
  have c : Tendsto Profile.tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := c.add (tendsto_const_nhds (x:=(g/8)*firstCost r S.rate₀ m 1 0) |>.div_atTop ((tendsto_pow_atTop (by decide : 1 ≠ 0)).comp top))
  rw [add_zero] at t
  let B u := (o u).product.im / distance L (fraction (separationIndex v l u))
  have zero : Tendsto (fun u => Profile.curve hL hg v l u - B u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [on_profile r hL hg hl small hm D 0] with u q
    rw [Real.norm_eq_abs]
    exact (q (o u)).le
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero,B] using
    e.response.sub (zero.comp e.unbounded)

#print axioms profile_product

theorem joint_limit (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P m,
        fullFamily S r hL g v P ∧ 0 ≤ m ∧
        (∀ u w, Nonempty (First S r hL g v m u w)) ∧
        (∀ minimum : ℕ → ℕ, ∃ D : Profile.Run S r hL hg v P, ∀ u, minimum u ≤ (D u).w) ∧
        ∀ D : Profile.Run S r hL hg v P, ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
          ∃ y f, StrictMono f ∧ Profile.Limit D (a ∘ f) y ∧
          ∀ o : ∀ u, First S r hL g v m u ((D u).w-1),
            Tendsto (fun i => (o (a (f i))).product.im /
              distance L (fraction (separationIndex v l (a (f i))))) atTop
              (𝓝 (Profile.total y)) := by
  obtain ⟨l,S,r,hl,d,p,q⟩ := choose_rule ht
  refine ⟨l,S,r,hl,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.mul_const g).div_const 4
  have y : Tendsto (fun L : ℝ => (L*g/4)^3) (𝓝[>] 0) (𝓝 0) := by simpa using x.pow 3
  filter_upwards [x.eventually (ge_mem_nhds zero_lt_one),
    y.eventually (ge_mem_nhds S.valid)] with L small size hL
  filter_upwards [first_family S r hL hg hl d p q small size,
    complete S r hL hg hl d p q small size] with v ready paths
  obtain ⟨m,hm,o⟩ := ready
  obtain ⟨P,b⟩ := paths
  refine ⟨P,m,b,hm,o,Profile.can_choose (by omega) hg b,fun D a ha => ?_⟩
  obtain ⟨z,f,hf,e⟩ := Profile.extract (by omega) small D ha
  exact ⟨z,f,hf,e,profile_product r hL hg (by omega) small hm e⟩

#print axioms joint_limit

#print axioms diagonal_gain
end YMCS.Torus.ParityClover.Grid
end
```
