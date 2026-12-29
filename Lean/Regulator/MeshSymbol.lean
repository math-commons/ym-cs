import TorusFourier
import IntervalSymbol
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Finset Real
namespace YMCS.Torus.Cells
open YMCS.TreeQuotient
noncomputable section
open scoped Classical
variable {l : ℕ+} {M : Shape}

/-! Identify each actual character over the output mode with a distinct
lift in the analytic chart. We use the argument interval (-π,π]. -/

def freq (p : Mode M) (i : Axis) := Complex.arg (p (Prediction.d M i))

def momenta (p : Mode M) : IntervalSymbol.Modes := fun i => (freq p i : ℂ)

lemma character (p : Mode M) (i : Axis) :
    AliasStrip.u (momenta p i) = p (Prediction.d M i) := by
  unfold AliasStrip.u momenta freq
  rw [mul_comm]
  simpa only [p.norm_apply,Complex.ofReal_one,one_mul] using
    Complex.norm_mul_exp_arg_mul_I (p (Prediction.d M i))

theorem actual_symbol (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    symbol l M p i = IntervalSymbol.symbol l.val (momenta p) i := by
  have e (j : Axis) : (wave p).R l.val (Prediction.d (fine l M) j) =
      AliasStrip.digit l.val (momenta p j) := by
    unfold Wave.R AliasStrip.digit
    rw [character,← Fin.sum_univ_eq_sum_range]
    rfl
  have f (j : Axis) : (wave p).R l.val (-Prediction.d (fine l M) j) =
      AliasStrip.digit l.val (-momenta p j) := by
    have neg : AliasStrip.u (-momenta p j) = p (-Prediction.d (fine l M) j) := by
      rw [p.map_neg_eq_inv,← character,AliasStrip.u,AliasStrip.u,mul_neg,Complex.exp_neg]
    unfold Wave.R AliasStrip.digit
    rw [neg,← Fin.sum_univ_eq_sum_range]
    rfl
  simp only [symbol,factor,Wave.A,IntervalSymbol.symbol,e,f]

lemma branch (p : Mode (fine l M)) (i : Axis) :
    ∃ m : ℤ, (l.val:ℝ) * freq p i =
      freq (foldMode l M p) i + 2*π*m := by
  have h := folded (l := l) (M := M) p i
  rw [← character,← character] at h
  unfold AliasStrip.u at h
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
  refine ⟨m,?_⟩
  have a := congrArg Complex.im hm
  simp [momenta] at a
  linarith

lemma centered {n : ℕ} {m : ℤ} {x y : ℝ} (hn : 0 < n)
    (hx : -π < x ∧ x ≤ π) (hy : -π < y ∧ y ≤ π)
    (e : n*x = y + 2*π*m) : |(m:ℝ)| ≤ n / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have lo : -(n:ℝ)-1 < 2*m := by
    apply lt_of_mul_lt_mul_left _ pi_pos.le
    linarith [mul_lt_mul_of_pos_left hx.1 hn']
  have hi : 2*(m:ℝ) < n+1 := by
    apply lt_of_mul_lt_mul_left _ pi_pos.le
    linarith [mul_le_mul_of_nonneg_left hx.2 hn'.le]
  have a : -(n:ℤ)-1 < 2*m := by exact_mod_cast lo
  have b : 2*m < (n:ℤ)+1 := by exact_mod_cast hi
  have c : 2*|(m:ℝ)| ≤ n := by
    exact_mod_cast (show 2*|m| ≤ (n:ℤ) by rw [abs_eq_max_neg]; omega)
  linarith

def label (l : ℕ+) (M : Shape) (p : Mode (fine l M)) : Aliases.Index :=
  let m (i : Axis) := (branch (l := l) (M := M) p i).choose
  (m 0,m 1,m 2)

lemma equation (p : Mode (fine l M)) (i : Axis) :
    (l.val:ℝ) * freq p i =
      freq (foldMode l M p) i + 2*π*(IntervalSymbol.idx (label l M p) i) := by
  have e := (branch (l := l) (M := M) p i).choose_spec
  fin_cases i <;> exact e

lemma chart (p : Mode (fine l M)) (hl : 2 ≤ l.val) :
    IntervalSymbol.Chart l.val (label l M p) (momenta p) := by
  right
  intro i
  have a := equation (l := l) (M := M) p i
  have bounds {N : Shape} (w : Mode N) : -π < freq w i ∧ freq w i ≤ π :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  refine ⟨by exact_mod_cast hl,centered l.property (bounds _) (bounds _) a,?_,?_⟩
  · simp only [momenta,Complex.ofReal_re,a,add_sub_cancel_right]
    exact (Complex.abs_arg_le_pi _).trans (by linarith [pi_pos])
  · norm_num [momenta]

theorem mode_ext {p q : Mode M} (h : ∀ i, freq p i = freq q i) : p = q := by
  have e (i) : p (Prediction.d M i) = q (Prediction.d M i) := by
    rw [← character,← character]
    simp only [momenta,h]
  ext x
  have a : (∑ i, (x i).val • Prediction.d M i) = x := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Prediction.d]
    rw [sum_eq_single j]
    · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro i _ ne
      rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
    · simp
  change (wave p).χ x = (wave q).χ x
  rw [← a]
  rw [Wave.factor,Wave.factor]
  refine prod_congr rfl (fun i _ => ?_)
  rw [Wave.power,Wave.power]
  exact congrArg (fun z : ℂ => z ^ (x i).val) (e i)

def lifted (l : ℕ+) (q : Mode M) (m : Aliases.Index) : IntervalSymbol.Modes :=
  fun i => (((freq q i + 2*π*(IntervalSymbol.idx m i)) / l.val : ℝ) : ℂ)

lemma recover (q : Mode M) (p : Mode (fine l M)) (hp : p ∈ fiber l q) :
    lifted l q (label l M p) = momenta p := by
  funext i
  have e := equation (l := l) (M := M) p i
  rw [(mem_filter.mp hp).2] at e
  unfold lifted momenta
  rw [← e,mul_div_cancel_left₀ _ (by exact_mod_cast l.property.ne' : (l.val:ℝ) ≠ 0)]

lemma distinct (l : ℕ+) (q : Mode M) : Set.InjOn (label l M) ↑(fiber l q) := by
  intro p hp r hr eq
  have e := (recover q p hp).symm.trans ((congrArg (lifted l q) eq).trans (recover q r hr))
  exact mode_ext (fun i => Complex.ofReal_injective (congrFun e i))

lemma all_charts (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :
    IntervalSymbol.Chart l.val (label l M p) (momenta p) := by
  by_cases h : 2 ≤ l.val
  · exact chart p h
  have e : l.val = 1 := Nat.le_antisymm (by omega) l.property
  have z (i) : IntervalSymbol.idx (label l M p) i = 0 := by
    have bounds {N : Shape} (w : Mode N) : -π < freq w i ∧ freq w i ≤ π :=
      ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
    have a := centered l.property (bounds _) (bounds _)
      (equation (l := l) (M := M) p i)
    have b : 2*|IntervalSymbol.idx (label l M p) i| ≤ (l.val:ℤ) := by
      have g := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp a
      rw [mul_comm] at g
      exact_mod_cast g
    rw [abs_eq_max_neg] at b
    omega
  exact Or.inl ⟨e,Prod.ext (z 0) (Prod.ext (z 1) (z 2))⟩

def actual (l : ℕ+) (q : Mode M) : IntervalSymbol.Fiber l.val where
  labels := (fiber l q).image (label l M)
  lifts := lifted l q
  valid := by
    rintro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    rw [recover q p hp]
    exact all_charts l M p

open scoped ComplexConjugate

lemma conjugate_digit (n : ℕ) (x : ℝ) :
    conj (AliasStrip.digit n (x:ℂ)) = AliasStrip.digit n (-(x:ℂ)) := by
  simp [AliasStrip.digit,AliasStrip.u,← Complex.exp_conj]

lemma pair_mesh (l : ℕ+) (q : Mode M) (i : Axis) (p : Mode (fine l M))
    (hp : p ∈ fiber l q) :
    IntervalSymbol.pair (actual l q) (label l M p) i =
      symbol l M p i * conj (symbol l M p i) := by
  have e (j) : conj (AliasStrip.digit l.val (-momenta p j)) =
      AliasStrip.digit l.val (- -momenta p j) := by
    simpa only [momenta,Complex.ofReal_neg] using conjugate_digit l.val (-freq p j)
  unfold IntervalSymbol.pair
  simp only [actual,recover q p hp,actual_symbol,IntervalSymbol.symbol,map_div₀,map_natCast,
    map_mul,map_pow,map_prod,e]
  simp only [momenta,conjugate_digit]

theorem noise_mesh (l : ℕ+) (q : Mode M) (i : Axis) :
    ‖∑ p ∈ fiber l q, symbol l M p i * conj (symbol l M p i)‖ ≤
      27 * IntervalSymbol.A^2 / (l.val:ℝ)^2 := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (IntervalSymbol.noise_bound (actual l q) i)
  change _ = ∑ m ∈ (fiber l q).image (label l M), IntervalSymbol.pair (actual l q) m i
  rw [sum_image (distinct l q)]
  exact sum_congr rfl fun p hp => (pair_mesh l q i p hp).symm

lemma prior {b : ℕ+} (hb : 2 ≤ b.val) (r : Mode (fine b M))
    (l : ℕ+) (p : Mode (fine l (fine b M))) (hp : p ∈ fiber l r) (i : Axis) :
    IntervalSymbol.Earlier l.val b.val (IntervalSymbol.idx (label b M r) i)
      (momenta p i) := by
  have bounds {N : Shape} (w : Mode N) : -π < freq w i ∧ freq w i ≤ π :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have a := equation (l := b) (M := M) r i
  have c := equation (l := l) (M := fine b M) p i
  rw [(mem_filter.mp hp).2] at c
  refine ⟨by exact_mod_cast l.property,by exact_mod_cast hb,
    centered b.property (bounds _) (bounds _) a,?_,?_,?_⟩
  · exact (Complex.abs_arg_le_pi _).trans (by linarith [pi_pos])
  · refine ⟨IntervalSymbol.idx (label l (fine b M) p) i,?_⟩
    simp only [momenta,Complex.ofReal_re,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    rw [mul_comm (l.val:ℝ),mul_assoc,c,mul_add,a]
    ring_nf
    have f := Complex.abs_arg_le_pi (foldMode b M r (Prediction.d M i))
    unfold freq
    linarith [pi_pos]
  · norm_num [momenta]

def terms (l : ℕ+) (q : Mode M) (i : Axis) (f : Mode (fine l M) → ℂ) :=
  ∑ p ∈ fiber l q, symbol l M p i * conj (symbol l M p i) * f p

def bare (l : ℕ+) (q : Mode M) (i : Axis) :=
  terms l q i fun p => (IntervalSymbol.omega (momenta p))⁻¹

def noise (l : ℕ+) (q : Mode M) (i : Axis) :=
  terms l q i fun _ => 1

lemma bare_eq (l : ℕ+) (q : Mode M) (i : Axis) :
    bare l q i =
      ∑ m ∈ (actual l q).labels, IntervalSymbol.pair (actual l q) m i *
        (IntervalSymbol.omega ((actual l q).lifts m))⁻¹ := by
  unfold bare terms
  rw [show (actual l q).labels = (fiber l q).image (label l M) from rfl,sum_image (distinct l q)]
  refine sum_congr rfl fun p hp => ?_
  rw [pair_mesh l q i p hp,show (actual l q).lifts (label l M p) = momenta p from recover q p hp]

lemma noise_eq (l : ℕ+) (q : Mode M) (i : Axis) :
    noise l q i = ∑ m ∈ (actual l q).labels, IntervalSymbol.pair (actual l q) m i := by
  unfold noise terms
  rw [show (actual l q).labels = (fiber l q).image (label l M) from rfl,sum_image (distinct l q)]
  refine sum_congr rfl fun p hp => ?_
  rw [pair_mesh l q i p hp,mul_one]

/-- The Wilson covariance estimate over the genuine character fibers of
the rectangular grids. The earlier product can be one. The suffix
products of the noise insertions grow at least geometrically. -/
theorem covariance_mesh {b : ℕ+} (hb : 2 ≤ b.val) (r : Mode (fine b M))
    (hm : ∃ i, IntervalSymbol.idx (label b M r) i ≠ 0)
    (l : ℕ+) (d : ℕ) (a : ℕ → ℕ+) (ha : ∀ j ∈ range d, (2:ℝ)^j ≤ (a j).val)
    (τ : ℂ) (i : Axis) :
    ‖bare l r i + τ * ∑ j ∈ range d, noise (a j) r i‖ ≤
      (3456 + 144 * ‖τ‖) * IntervalSymbol.A^2 * (b.val:ℝ)^2 /
        Aliases.length (label b M r)^2 := by
  simp only [bare_eq,noise_eq]
  have bounds {N : Shape} (w : Mode N) (k : Axis) : -π < freq w k ∧ freq w k ≤ π :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  refine IntervalSymbol.covariance _ hm (actual l r) ?_ (by exact_mod_cast hb)
    (fun k => centered b.property (bounds _ k) (bounds _ k)
      (equation (l := b) (M := M) r k)) d (fun j => (a j).val)
      (fun j => actual (a j) r) ha τ i
  intro m h k
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  rw [show (actual l r).lifts (label l (fine b M) p) = momenta p from recover r p hp]
  exact prior hb r l p hp k

end
end YMCS.Torus.Cells
