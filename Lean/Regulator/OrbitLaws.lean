import GaugeJet

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {X J : Type*} (F : Series X) (A : X → Series J) {d : ℕ}

variable [Fintype X] (start : ∀ m : X →₀ ℕ, (slots m).card < 2 → entry m F = 0)
    {V : ℝ → X → Series J} {B : X → Series J} (g : X → Series J)

lemma approach : Tendsto (fun s : ℝ => s) line (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

omit [Fintype X] in
lemma tangent (h : Tendsto V line (𝓝 B)) :
    Tendsto (fun s : ℝ => g + s • V s) line (𝓝 g) := by
  simpa using (tendsto_const_nhds (x := g)).add (approach.smul h)

include start
theorem second (h : Pure F g) : jet F g 2 = 0 := by
  obtain ⟨V,B,hv,e⟩ := h.path
  refine tendsto_nhds_unique (quadratic F g start (tangent g hv))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [e] with s hs
  rw [hs,smul_zero]

theorem third (h : Pure F g) (h' : Slides F g) : jet F g 3 = 0 := by
  obtain ⟨V,B,hv,e⟩ := h.path
  have hh := tangent g hv
  have z : Tendsto (fun s => -(s • jet F (V s) 2)) line (𝓝 0) := by
    simpa using (approach.smul (jet_limit F B hv 2)).neg
  refine tendsto_nhds_unique (coefficients F g hh approach 3) (z.congr' ?_)
  filter_upwards [e,fits g hh,self_mem_nhdsWithin] with s he hs hn
  have hn' : s ≠ 0 := hn
  have q := extract F _ start hs hn'
  rw [he,smul_zero,reduce F _ hs 2,sideways F _ start g h',add_sub_cancel_left,
    jet_scale] at q
  exact (smul_right_injective _ hn') (by
    dsimp only
    rw [smul_neg,smul_smul,← sq]; exact neg_eq_of_add_eq_zero_right q.symm)

theorem flat (h : Pure F g) : Laws F A g 3 :=
  ⟨Or.inl rfl,start,second F start g h,fun e => absurd e (by decide)⟩

theorem invariant (h : Pure F g) (slide : Slides F g) : Laws F A g 4 :=
  ⟨Or.inr rfl,start,third F start g h slide,
    fun _ => sideways F A start g slide⟩

end
end YMCS.Ward
