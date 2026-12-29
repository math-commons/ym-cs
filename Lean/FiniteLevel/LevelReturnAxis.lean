import TimeSquare
import JensenBoxes
import SeedLines

/-!
A sufficient five-box test using only 211 straight cells.
The inequalities are hypotheses on uncut, common-mesh log traces.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
namespace YMCS.Marked.FiniteLevel.FiveBox.OneAxis

def h : Shape3 := (2,1,1)

structure Test (F : Logs) (δ : ℝ) : Prop where
  u11 : cellDiff F h (2,1,1) ≤ δ
  u31 : cellDiff F h (2,3,1) ≤ δ
  u33 : cellDiff F h (2,3,3) ≤ δ
  low : -2 * δ ≤ cellDiff F h (1,2,1) + cellDiff F h (1,2,2)

/-- Subtract the affine function through 111 and 211. -/
def d (F : Logs) (s : Shape3) :=
  F s - F little - (vol s - 1) * (F h - F little)

def Mid (F : Logs) : Prop :=
  ∀ t x y : ℕ, 0 < t →
    2 * d F (t+1,x,y) ≤ d F (t,x,y) + d F (t+2,x,y)

theorem schedule_mid (B : Schedule) (l j : ℕ) : Mid (B.logs l j) := by
  intro t x y ht
  have p : 0 ≤ Torus.beta 1 (B.spacing j) := by
    have a := B.spacing_pos j
    unfold Torus.beta
    positivity
  have m := single_mid p (l:ℤ) (t * B.count j) (B.side j x).val (B.side j y).val
    (Nat.mul_pos ht (B.count_pos j)) 0 (B.count j) (2 * B.count j) (by omega)
  have raw : 2 * B.logs l j (t+1,x,y) ≤ B.logs l j (t,x,y) + B.logs l j (t+2,x,y) := by
    rw [B.log_eq l j (t:=t+1) (by omega), B.log_eq l j ht, B.log_eq l j (t:=t+2) (by omega)]
    simpa only [Schedule.panelLog, Nat.add_mul, one_mul, Nat.add_zero] using m
  simp only [d, vol, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [raw]

variable {F : Logs} {δ : ℝ} {r : ℕ}

lemma turn (c : CyclicLogs F) (a b e : ℕ) (p : 0<a) (q : 0<b) (s : 0<e) :
    d F (a,b,e) = d F (e,a,b) := by
  simp only [d, vol, c _ _ _ p q s]
  ring

lemma jump (F : Logs) (a b e : ℕ) :
    cellDiff F h (a,b,e) = d F (2*a,b,e) - d F (a,b,e) := by
  simp [cellDiff, d, vol, h]
  ring

lemma upper (m : Mid F) (x y : ℕ) (u : cellDiff F h (2,x,y) ≤ δ) :
    d F (3,x,y) - d F (1,x,y) ≤ δ ∧
    2 * (d F (3,x,y) - d F (2,x,y)) ≤ δ := by
  rw [jump] at u
  constructor <;> linarith only [u, m 1 x y (by decide), m 2 x y (by decide)]

/-- Tensor midpoint inequality via the existing Wilson deficit. -/
lemma center (c : CyclicLogs F) (m : Mid F) :
    8 * d F big ≤ 3 * d F triple + 3 * d F sheet + d F cube := by
  have z : d F little = 0 := by norm_num [d, vol, little]
  have q : CyclicLogs (d F) := turn c
  have b (x y : ℕ) : 0 ≤ ConvexMesh.lineBend (d F) x y := by
    unfold ConvexMesh.lineBend
    linarith only [m 1 x y (by decide)]
  have w : 0 ≤ deficit (d F) := by
    rw [ConvexMesh.deficit_split q]
    linarith only [b 1 1, b 1 3, b 3 1, b 3 3, b 1 2, b 3 2, b 2 2]
  rw [deficit, z] at w
  linarith only [w]

lemma bounds (c : CyclicLogs F) (m : Mid F) (v : Test F δ) :
    -2 * δ ≤ d F big ∧
    2 * d F triple ≤ δ ∧
    d F sheet - d F triple ≤ δ ∧ d F cube - d F sheet ≤ δ := by
  have z : d F (2,1,1) = 0 := by norm_num [d, vol, h]
  have lo := v.low
  rw [jump, jump] at lo
  have a := turn c 2 1 1 (by decide) (by decide) (by decide)
  have b := turn c 2 2 1 (by decide) (by decide) (by decide)
  have e := turn c 3 1 1 (by decide) (by decide) (by decide)
  have f := turn c 1 3 1 (by decide) (by decide) (by decide)
  have g := turn c 3 3 1 (by decide) (by decide) (by decide)
  unfold big triple sheet cube
  refine ⟨?_, ?_, ?_, (upper m 3 3 v.u33).1⟩
  · linarith only [lo, a, b, z]
  · linarith only [e, f, z, (upper m 1 1 v.u11).2]
  · linarith only [g, f, (upper m 3 1 v.u31).1]

lemma shift (F : Logs) (s : Shape3) :
    errorAt F s = d F s - (vol s - 1) * d F big / 7 := by
  norm_num [errorAt, offset, bulk, d, vol, big]
  ring

theorem fit (c : CyclicLogs F) (m : Mid F) (v : Test F δ)
    (budget : 15 * δ ≤ tolerance r)
    (w : exp (offset F) ≤ (r:ℝ)+1/8) : Fit F r := by
  obtain ⟨lo, a, b, e⟩ := bounds c m v
  have u := center c m
  refine of_cells w ?_
  intro s hs
  rw [cell_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [shift]
  have va : vol triple = 3 := by norm_num [vol, triple]
  have vb : vol sheet = 9 := by norm_num [vol, sheet]
  have ve : vol cube = 27 := by norm_num [vol, cube]
  rcases hs with rfl | rfl | rfl <;> simp only [va, vb, ve, abs_le] <;>
    constructor <;> linarith only [lo, a, b, e, u, budget]

theorem boxes {B : Schedule} {l : ℕ}
    (v : ∃ᶠ j in atTop, ∃ δ : ℝ, 15 * δ ≤ tolerance r ∧
      exp (offset (B.logs l j)) ≤ (r:ℝ)+1/8 ∧ Test (B.logs l j) δ) :
    B.Boxes l r := by
  refine v.mono ?_
  rintro j ⟨δ,b,w,t⟩
  exact fit (B.rotation l j) (schedule_mid B l j) t b w

/-- One joint upper bound. Every entry is a log ratio of actual integrated
Wilson densities, with the effective and original densities on the same graph. -/
def combo (B : Schedule) (l j : ℕ) :=
  let b := Decimation.bill B l j
  7*b 2 1 1 + 4*b 2 3 1 + b 2 3 3 - 8*(b 1 1 1 + b 1 2 1 + b 1 2 2)

lemma step (B : Schedule) (l j x y : ℕ) (p : 0<x) (q : 0<y) :
    B.logs l j (3,x,y) - B.logs l j (1,x,y) ≤ Decimation.bill B l j 2 x y := by
  have a := schedule_mid B l j 1 x y (by decide)
  have b := schedule_mid B l j 2 x y (by decide)
  rw [Decimation.bill_log B l j (by decide) p q]
  norm_num [d,vol] at a b
  linarith only [a,b]

theorem dominates (B : Schedule) (l j : ℕ) :
    deficit (B.logs l j) ≤ combo B l j := by
  have c := B.rotation l j
  have e := c 3 1 1 (by decide) (by decide) (by decide)
  have f := c 1 3 1 (by decide) (by decide) (by decide)
  have g := c 3 3 1 (by decide) (by decide) (by decide)
  have a := c 2 1 1 (by decide) (by decide) (by decide)
  have b := c 2 2 1 (by decide) (by decide) (by decide)
  unfold deficit combo little triple sheet cube big
  dsimp only
  rw [Decimation.bill_log B l j (t:=1) (x:=1) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log B l j (t:=1) (x:=2) (y:=1) (by decide) (by decide) (by decide),
    Decimation.bill_log B l j (t:=1) (x:=2) (y:=2) (by decide) (by decide) (by decide)]
  linarith only [a, b, e, f, g, step B l j 1 1 (by decide) (by decide),
    step B l j 3 1 (by decide) (by decide), step B l j 3 3 (by decide) (by decide)]

theorem combo_boxes {B : Schedule} {l : ℕ}
    (v : ∃ᶠ j in atTop, exp (offset (B.logs l j)) ≤ (r:ℝ)+1/8 ∧
      1024 * combo B l j ≤ tolerance r) : B.Boxes l r := by
  apply Schedule.JensenTest.boxes
  exact v.mono fun j a => ⟨a.1, by linarith only [a.2, dominates B l j]⟩

#print axioms boxes
#print axioms combo_boxes
end YMCS.Marked.FiniteLevel.FiveBox.OneAxis
