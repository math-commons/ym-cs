import ScalarGerm

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J L : Type*} [Fintype X] (F : Series X)

open Filter
open scoped Topology

variable (a b : X → L) (start : ∀ m : X →₀ ℕ, (slots m).card < 2 → entry m F = 0)

def RealPure := ∀ φ : L → ℝ, ∃ V : ℝ → X → ℝ, ∃ B, Tendsto V line (𝓝 B) ∧
    ∀ᶠ s in line, value F (s • (grad a b φ + s • V s)) = 0

def RealSlide := ∀ (U : X → ℝ) (φ : L → ℝ), ∃ V W : ℝ → X → ℝ,
  Tendsto V line (𝓝 (U+grad a b φ)) ∧ Tendsto W line (𝓝 U) ∧
    ∀ᶠ s in line, value F (s • V s) = value F (s • W s)

theorem eventual {V : ℝ → X → ℝ} {A} (h : Tendsto V line (𝓝 A)) :
    ∀ᶠ s in line, subst F (s • put (V s)) = const Empty (value F (s • V s)) := by
  have near : Tendsto (fun s => s • V s) line (𝓝 0) := by
    simpa using approach.smul h
  filter_upwards [near.norm.eventually (ge_mem_nhds (by simp : ‖(0:X → ℝ)‖ < 1))] with s hs
  rw [← down]
  exact represents F _ (fun i => (norm_le_pi_norm (s • V s) i).trans hs)

lemma path (h : RealPure F a b) (φ : L → ℝ) : Pure F (put (grad a b φ)) := by
  obtain ⟨V,B,hv,e⟩ := h φ
  refine ⟨fun s => put (V s),put B,(cont_put.tendsto B).comp hv,?_⟩
  have g : Tendsto (fun s => grad a b φ + s • V s) line (𝓝 (grad a b φ)) := by
    simpa using (tendsto_const_nhds (x := grad a b φ)).add (approach.smul hv)
  filter_upwards [eventual F g,e] with s hs he
  rw [he,map_zero,push,down] at hs
  exact hs

include start
theorem quadraticTest (h : RealSlide F a b) (A : X → ℝ) (φ : L → ℝ) :
    jetC F 2 A = jetC F 2 (A-grad a b φ) := by
  obtain ⟨V,W,hv,hw,e⟩ := h (A-grad a b φ) φ
  rw [sub_add_cancel] at hv
  apply faithful
  rw [subform,subform]
  have hV : Tendsto (fun s => put (V s)) line (𝓝 (put A)) :=
    (cont_put.tendsto A).comp hv
  have hW : Tendsto (fun s => put (W s)) line (𝓝 (put (A-grad a b φ))) :=
    (cont_put.tendsto _).comp hw
  refine tendsto_nhds_unique (quadratic F _ start hV)
    ((quadratic F _ start hW).congr' ?_)
  filter_upwards [e,eventual F hv,
    eventual F hw] with s hs a1 a2
  rw [a1,a2,hs]

theorem cubicTest (h : RealPure F a b) (k : RealSlide F a b) (φ : L → ℝ) :
    jetC F 3 (grad a b φ) = 0 := by
  apply faithful
  rw [subform,map_zero]
  obtain ⟨V,B,hv,e⟩ := (path F a b h φ).path
  have hh := tangent (put (grad a b φ)) hv
  have z : Tendsto (fun s => -(s • jet F (V s) 2)) line (𝓝 0) := by
    simpa using (approach.smul (jet_limit F B hv 2)).neg
  refine tendsto_nhds_unique (coefficients F _ hh approach 3) (z.congr' ?_)
  have rule (U : X → Series Empty) :
      jet F U 2 = jet F (U-put (grad a b φ)) 2 := by
    have e' : put (grad a b φ) = grad a b (put φ) := by
      funext i; simp [put,grad]
    rw [e']
    exact mixed F a b (quadraticTest F a b start k) _ _
  filter_upwards [e,fits _ hh,self_mem_nhdsWithin] with s he hs hn
  have hn' : s ≠ 0 := hn
  have q := extract F _ start hs hn'
  rw [he,smul_zero,reduce F _ hs 2,rule,add_sub_cancel_left,jet_scale] at q
  exact (smul_right_injective _ hn') (by
    dsimp only
    rw [smul_neg,smul_smul,← sq]; exact neg_eq_of_add_eq_zero_right q.symm)

theorem laws (h : RealPure F a b) (k : RealSlide F a b) (A : X → Series J) (g : L → Series J) :
    Laws F A (grad a b g) 4 :=
  ⟨Or.inr rfl,start,pure F a b 3 (cubicTest F a b start h k) g,
    fun _ => mixed F a b (quadraticTest F a b start k) A g⟩

end Scalar

end
end YMCS.Ward
