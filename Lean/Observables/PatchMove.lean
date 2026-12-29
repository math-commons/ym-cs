import PatchRows

/-!
# Relocating nearby analytic rows to the same terminal cell
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}

variable {E : Angles R G}

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}

open YMCS.Torus.Prediction

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}


def pinned (M : Shape) (z : Axis → ℝ) :=
  address M (fun _ : Fin 1 => z) 0

def pinCost (p : Setup l τ k) (N : Shape) (z : Axis → ℝ) :=
  siteCost p.s₂.r p.s₂.disk.data.pos.le (pinned N z)

def reach (p : Setup l τ k) (D : ℝ) :=
  Real.exp (p.s₂.r*3) * Real.exp (p.s₂.r*D)

lemma reach_pos (p : Setup l τ k) (D : ℝ) : 0 < reach p D := by unfold reach;positivity

lemma row_move (p : Setup l τ k) {D : ℝ} {y : Site (Cells.fine (dilation l d₁) N)}
    (e : dist (locate (pinned _ v₀)) (locate y) ≤ D) (Z : Series (AngleSlot N)) :
    cost (pinCost p N v₀) Z ≤ reach p D * cost (rowCost p d₁ N y) Z := by
  let x := pinned (Cells.fine (dilation l d₁) N) v₀
  have m : dist (inUnits l d₁ x) (inUnits l d₁ y) ≤ D := by
    rw [inUnits,inUnits,Ward.Path.scaled (units_nonneg _ _)]
    exact (mul_le_of_le_one_left dist_nonneg (Ward.Path.ratio_one _)).trans e
  have v := shiftCost (dilation l d₁) (locate ∘ AnalyticHistory.tail (M:=N))
    p.s₂.disk.data.pos.le x Z
  have b : parent (dilation l d₁) N x = pinned N v₀ := address_parent _ _ _ _
  rw [b] at v
  unfold reach
  rw [mul_assoc]
  refine v.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (moveCost (markCorner (dilation l d₁) N) p.s₂.disk.data.pos.le
    (inUnits l d₁ x) (inUnits l d₁ y) Z).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left m p.s₂.disk.data.pos.le)) (SpatialCost.nonneg ..)

def Charged (p : Setup l τ k) (v : Axis → ℝ) (g : Field N → ℂ) (B : ℝ) :=
  ∃ Z, cost (pinCost p N v) Z ≤ B ∧ FieldSeries p.t p.c g Z

def turnEntry (J : Field N → AngleSlot M → ℝ) (a : Axis) (x : Site M)
    (i j : Axis) (U : Field N) :=
  angleEntry J a x i U + angleEntry J a (x + Prediction.d M i) j U -
    angleEntry J a (x + Prediction.d M j) i U - angleEntry J a x j U

theorem SmoothRows.link_at (v : SmoothRows p C₀ d₁ J₁ X₁)
    {D : ℝ} {y : Site (Cells.fine (dilation l d₁) N)}
    (e : dist (locate (pinned _ v₀)) (locate y) ≤ D) (a i : Axis) :
    Charged p v₀ (angleEntry J₁ a y i) (reach p D * C₀ * stepSize l d₁^2) := by
  rw [step_sq,← units_eq,mul_assoc]
  exact ⟨_,(row_move p e _).trans
    (mul_le_mul_of_nonneg_left (v.link a y i) (reach_pos ..).le),v.reads a y i⟩

theorem SmoothRows.curl_at (v : SmoothRows p C₀ d₁ J₁ X₁)
    (z : Axis → ℝ) (a i j : Axis) :
    Charged p z (turnEntry J₁ a (pinned _ z) i j) (reach p 0 * C₀ * stepSize l d₁^4) := by
  let x := pinned (Cells.fine (dilation l d₁) N) z
  rw [show stepSize l d₁^4 = stepSize l d₁^2*stepSize l d₁^2 by ring,step_sq,← units_eq,
    ← mul_assoc,mul_assoc (reach p 0),mul_assoc (reach p 0)]
  refine ⟨_,(row_move p (dist_self (locate x)).le _).trans
    (mul_le_mul_of_nonneg_left (v.curl a x i j) (reach_pos ..).le),fun u b h => ?_⟩
  rw [Ward.Path.curl,map_sub,map_sub,map_add]
  simp only [v.reads _ _ _ u b h]
  rfl

def changeFee (p : Setup l τ k) (D : ℝ) := 3*(D+1)*reach p (4*(D+1))

theorem SmoothRows.loop_at (v : SmoothRows p C₀ d₁ J₁ X₁) (c : 0 < C₀)
    {D : ℝ} {y : Site (Cells.fine (dilation l d₁) N)}
    (e : dist (locate (pinned _ v₀)) (locate y) ≤ D) (i j : Axis) (a b : Color) :
    Charged p v₀ (fun U => loopEntry p J₁ i j a b y U -
      loopEntry p J₁ i j a b (pinned _ v₀) U) (changeFee p D*C₀*stepSize l d₁^5) := by
  let x := pinned (Cells.fine (dilation l d₁) N) v₀
  choose A u w using v.adjacent i j a b
  have g := reach_pos p (4*(D+1))
  have t := step_pos l d₁
  let B := reach p (4*(D+1)) * (C₀ * stepSize l d₁^5)
  have s : 0 ≤ B := by unfold B;positivity
  have z : sees y x (pinCost p N v₀) A locate B := by
    intro q r m
    have h : dist (locate x) (locate q) ≤ 4*(D+1) := by
      rw [dist_comm];exact r.trans (by change dist (locate x) (locate y) ≤ D at e;linarith)
    exact (row_move p h _).trans (mul_le_mul_of_nonneg_left (u q m) g.le)
  obtain ⟨Z,b₁,k⟩ := difference_read (p:=p) x y (loopEntry p J₁ i j a b) _ s A w z
  refine ⟨Z,b₁.trans ?_,k⟩
  have q := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left e 1) (by norm_num : (0:ℝ) ≤ 3)) s
  unfold changeFee
  refine q.trans_eq ?_
  unfold B
  ring

#print axioms reach_pos
#print axioms row_move
#print axioms SmoothRows.link_at
#print axioms SmoothRows.curl_at
#print axioms SmoothRows.loop_at

end YMCS.Marked.XJ.Match.Compatible.LocalLift
