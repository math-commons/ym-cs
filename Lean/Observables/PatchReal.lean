import PatchSum

/-!
# Three extension identities restricted to real physical inputs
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

open YMCS.Ward.Curvature
variable {K₀ : ℝ}

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}


def adjacentValue (p : Setup l τ k) (V : Field N → AngleSlot M → ℝ)
    (i j : Axis) (a b : Color) (x : Site M) (u : Axis) (U : Field N) :=
  loopEntry p V i j a b (x + Prediction.d _ u) U - loopEntry p V i j a b x U

def StepRoom (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (d : ℕ) (q : ℝ) :=
  ∀ n < d, ∀ a x j, ∃ f : Field (R n).M → ℂ,
    inputFee p (R n) (ClassicalLift.localWeight (R (n+1)) p.s₂.disk.data.pos x) q f ∧
    f 1 = 0 ∧ ∀ U, InPatch p U → angleEntry (V (n+1)) a x j U = f (view p (V n) U)

structure CoreTests (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (C D q K : ℝ) (d : ℕ) : Prop where
  read : ∀ n ≤ d, StageRead p (R n) (V n)
  room : 8*D*C ≤ 1 ∨ (0 ≤ q ∧ q < 1 ∧ StepRoom p R V d q)
  link : ∀ n ≤ d, ∀ a x i,
    LinkSum p R V (ClassicalLift.localWeight (R n) p.s₂.disk.data.pos x) C D n
      (fun U => (R n).b • angleEntry (V n) a x i U)
  first : ∀ i j a b x u,
    FaceSum p R V (ClassicalLift.localWeight (R d) p.s₂.disk.data.pos x) C
      (fun n => K*(R n).b) d (fun U => ((R d).b^3) • adjacentValue p (V d) i j a b x u U)

structure RealTests (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (C D q K : ℝ) (d : ℕ) : Prop
    extends CoreTests p R V C D q K d where
  turn : ∀ n ≤ d, ∀ a x i j,
    FaceSum p R V (ClassicalLift.localWeight (R n) p.s₂.disk.data.pos x) C (fun _ => K) n
      (fun U => ((R n).b^2) • turnEntry (V n) a x i j U)

lemma CoreTests.allowed (e : CoreTests p R₁ V₁ C₀ D₀ q₀ K₀ d₁) :
    Allowed p.s₂.disk.data.pos D₀ C₀ q₀ d₁ R₁ := by
  rcases e.room with h|⟨a,b,w⟩
  · exact Or.inl ⟨h,fun n q => (e.read n q).unit⟩
  refine Or.inr ⟨a,b,(e.read 0 (Nat.zero_le _)).unit,?_⟩
  intro n s i x j
  obtain ⟨f,c,y,v⟩ := w n s i x j
  exact first_link (e.read _ s.le) c y v ((e.read _ s).entries i x j)

lemma StageRead.turn (e : StageRead p R₀ V₀) (a : Axis) (x : Site R₀.M) (i j : Axis) :
    FieldSeries p.t p.c (turnEntry V₀ a x i j) (Ward.Path.curl (R₀.A a) x i j) := by
  intro u w h
  rw [Ward.Path.curl,map_sub,map_sub,map_add]
  simp only [e.entries _ _ _ u w h]
  rfl

theorem CoreTests.potential (e : CoreTests p R₁ V₁ C₀ D₀ q₀ K₀ d₁)
    (b : ∀ n ≤ d₁, (R₁ n).b = (l.val:ℝ)^n) :
    PotentialSteps p.s₂.disk.data.pos l C₀ D₀ d₁ R₁ := by
  refine ⟨b,?_⟩
  intro n h a x i
  exact (e.link n h a x i).charge (fun j q => e.read j (q.le.trans h))
    (chart_scale ((e.read n h).entries a x i) _)

theorem RealTests.pieces (e : RealTests p R₁ V₁ C₀ D₀ q₀ K₀ d₁) (g : Continuation.Gate p.t)
    (b : ∀ n ≤ d₁, (R₁ n).b = (l.val:ℝ)^n) :
    Pieces p.s₂.disk.data.pos l C₀ D₀ q₀ K₀ (p.t/2) d₁ R₁ := by
  refine ⟨e.potential b,e.allowed,?_⟩
  · intro n h a x i j
    obtain ⟨G,E,v,z,s⟩ := (e.turn n h a x i j).charge g (fun m q => e.read m (q.le.trans h))
    exact ⟨G,E,chart_unique (chart_scale ((e.read n h).turn a x i j) _) s,v,z⟩

theorem CoreTests.variation (e : CoreTests p R₁ V₁ C₀ D₀ q₀ K₀ d₁)
    (g : Continuation.Gate p.t) (i j : Axis) (a b : Color) (x : Site (R₁ d₁).M) (u : Axis) :
    ∃ Z, FirstTest p.s₂.disk.data.pos C₀ K₀ (p.t/2) R₁ d₁
      (ClassicalLift.localWeight (R₁ d₁) p.s₂.disk.data.pos x) Z ∧
      FieldSeries p.t p.c (adjacentValue p (V₁ d₁) i j a b x u) Z := by
  obtain ⟨G,E,c,v,w⟩ := (e.first i j a b x u).charge g (fun m q => e.read m q.le)
  let t := (R₁ d₁).b^3
  have z : t ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le (R₁ d₁).big).ne'
  refine ⟨t⁻¹ • (G + ∑ m ∈ range d₁, E m),⟨G,E,smul_inv_smul₀ z _,c,v⟩,?_⟩
  exact chart_equal (chart_scale w t⁻¹) (fun _ _ => inv_smul_smul₀ z _)

#print axioms CoreTests.allowed
#print axioms StageRead.turn
#print axioms CoreTests.potential
#print axioms RealTests.pieces
#print axioms CoreTests.variation

end YMCS.Marked.XJ.Match.Compatible.LocalLift
