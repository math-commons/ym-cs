import PatchLinear

/-!
# Charging first order link terms to the ordinary angle rows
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


abbrev Angles (R : Family p α) (G : α → Shape) := ∀ a, Field (R.grid a) → AngleSlot (G a) → ℝ
abbrev Triples (R : Family p α) := Axis → ∀ a, Field (R.grid a) → ℝ

def ReadsSmall (R : Family p α) (n : ℕ) (v : Triples R) :=
  ∀ i, Holds R n (fun a U => (v i a U : ℂ))

def generatorAt (R : Family p α) (v : Triples R) : Blocks R :=
  fun a U => Vacuum.algebra (fun i => p.t/2*v i a U)

variable {u₁ u₂ u₃ u₄ : Triples R}

lemma generator_diff (u v w x : Triples R) :
    generatorAt R (u+v-w-x) = generatorAt R u+generatorAt R v-generatorAt R w-generatorAt R x := by
  funext a U
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generatorAt,Vacuum.algebra] <;> ring

lemma ReadsSmall.fast (v : ReadsSmall R n u₁) : Fast R n (generatorAt R u₁) := by
  intro i j
  have t (k) := (v k).scale ((p.t:ℂ)/2)
  have s (k) := (t k).scale Complex.I
  fin_cases i <;> fin_cases j
  · convert s 0 using 1
    funext a U
    simp [generatorAt,cell,scalar,Vacuum.algebra]
  · convert (t 1).add (s 2) using 1
    funext a U
    simp [generatorAt,cell,scalar,Vacuum.algebra]
  · convert (t 1).neg.add (s 2) using 1
    funext a U
    simp [generatorAt,cell,scalar,Vacuum.algebra]
  · convert (s 0).neg using 1
    funext a U
    simp [generatorAt,cell,scalar,Vacuum.algebra]

structure Tangent (R : Family p α) (u : Triples R) (V : Spins R) : Prop where
  small : CloseToOne R 2 V
  tail : Fast R 4 (embed R V - 1 - generatorAt R u)

lemma ReadsSmall.tangent (v : ReadsSmall R 2 u₁)
    (e : ∀ a U, (V a U).val = NormedSpace.exp (generatorAt R u₁ a U)) :
    Tangent R u₁ V := by
  have r : Fast R 4 (embed R V - 1 - generatorAt R u₁) := by
    rw [show embed R V = fun a U => NormedSpace.exp (generatorAt R u₁ a U) from funext
      fun a => funext (e a)]
    exact v.fast.exponential
  refine ⟨close_of ?_,r⟩
  simpa only [sub_add_cancel] using (r.weaken (by decide : 2 ≤ 4)).add v.fast

lemma Tangent.pair (x : Tangent R u₁ U) (y : Tangent R u₂ V) :
    Fast R 4 (embed R (U*V)-1-generatorAt R u₁-generatorAt R u₂) := by
  have t := (x.tail.add y.tail).add (x.small.at.mul y.small.at)
  rw [map_mul]
  convert t using 1
  rw [sub_mul,mul_sub,mul_one,one_mul]
  abel

lemma Tangent.square (a : Tangent R u₁ U) (b : Tangent R u₂ V)
    (c : Tangent R u₃ W) (d : Tangent R u₄ Z)
    (e : ReadsSmall R 4 (u₁+u₂-u₃-u₄)) :
    CloseToOne R 4 ((U*V)*(W*Z)⁻¹) := by
  have q := e.fast
  rw [generator_diff] at q
  have h : Agrees R 4 (U*V) (W*Z) := by
    unfold Agrees
    convert ((a.pair b).sub (c.pair d)).add q using 1
    abel
  have t := h.right (c.small.mul d.small).inv
  rw [mul_inv_cancel] at t
  exact t

#print axioms generator_diff
#print axioms ReadsSmall.fast
#print axioms ReadsSmall.tangent
#print axioms Tangent.pair
#print axioms Tangent.square

end YMCS.Marked.XJ.Match.Compatible.LocalLift
