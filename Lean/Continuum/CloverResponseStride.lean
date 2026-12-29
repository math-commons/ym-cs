import CloverResponseNear
/-! One-step distance at wrapped edges and the mesh size needed for an interior stencil. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def Fine (N : Shape) (δ : ℝ) := ∀ i, (1:ℝ) / (N i).val ≤ δ

lemma stride (q : Fine N δ) (x : Site N) (i : Axis) : Near δ x (step x i) := by
  intro j
  have p : 0 < ((N j).val:ℝ) := by exact_mod_cast (N j).property
  by_cases e : i = j
  · subst i
    let m := ((x j).val + 1) / (N j).val
    have g : ((step x j) j).val + (N j).val * m = (x j).val + 1 := by
      simp only [step,Pi.add_apply,Pi.single_eq_same,ZMod.val_add,ZMod.val_one_eq_one_mod,
        Nat.add_mod_mod]
      exact Nat.mod_add_div _ _
    have z : (((step x j) j).val:ℝ) + (N j).val * (m:ℝ) = (x j).val + 1 := by
      exact_mod_cast g
    refine ⟨-(m:ℤ),?_⟩
    have w : posn (step x j) j - posn x j - (↑(-(m:ℤ)):ℝ) = 1 / (N j).val := by
      unfold posn
      push_cast
      field_simp
      linarith
    rw [w,abs_of_pos (by positivity)]
    exact q j
  refine ⟨0,?_⟩
  have g := (one_div_pos.mpr p).le.trans (q j)
  simpa [posn,step,Pi.single_eq_of_ne (Ne.symm e)] using g

lemma stride_back (q : Fine N δ) (x : Site N) (i : Axis) (s : Bool) :
    Near δ x (back x i s) := by
  cases s
  · have p : (0:ℝ) < (N i).val := by exact_mod_cast (N i).property
    exact self_near ((one_div_pos.mpr p).le.trans (q i)) x
  have e : step (back x i true) i = x := by simp [step,back]
  have b := stride q (back x i true) i
  rw [e] at b
  exact reverse b

lemma fine_eventually (h : L ∈ sizes) (p : 0 < δ) :
    ∀ᶠ r in approach (thermalNode (R:=1)) L, Fine r.sides δ := by
  obtain ⟨m,e⟩ := exists_nat_gt (1/δ)
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  filter_upwards [eventually_tall (r:=id) v.fst_nhds h v.snd_nhds m] with r a i
  have b : (0:ℝ) < (r.sides i).val := by exact_mod_cast (r.sides i).property
  have z : 1/δ < ((r.sides i).val:ℝ) := e.trans_le (Nat.cast_le.mpr (a i))
  rw [div_le_iff₀ b,mul_comm]
  exact ((div_lt_iff₀ p).mp z).le

end YMCS.Marked.Replicas
end
