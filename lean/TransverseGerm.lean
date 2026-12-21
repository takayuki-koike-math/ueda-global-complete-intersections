import DiscWindows

/-! # Openness of transverse coordinate discs along a divisor -/
open CategoryTheory TopologicalSpace Filter Metric
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion

namespace KT3.LaurentFamily.AdaptedLaurent
open Set ComplexGeometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : AdaptedLaurent F E)


theorem coordinates_of_chart (j : J) (x : E) (hx : x ∈ D.U) {n : ℕ}
    (c : OpenPartialHomeomorph E (PolydiscSpace n × ℂ)) (hc : x ∈ c.source)
    (hol : AnalyticOnNhd ℂ (D.z ∘ c.symm) c.target)
    (last : ∀ y ∈ c.source, D.w j (D.z y) = (c y).2)
    (reg : ∀ y ∈ D.U, D.w j (D.z y) ≠ 0 → y ∈ D.V) :
    Nonempty (D.Coordinates j x) :=
  ⟨⟨n,c.restrOpen D.U D.ho,⟨hc,hx⟩,fun _ hy => hy.2,
    fun _ hy => hol _ hy.1,fun _ hy => last _ hy.1,fun _ hy => reg _ hy.2⟩⟩

variable {D} {j : J} {x : E}

theorem Transverse.eventually_transverse (T : D.Transverse j x) :
    ∀ᶠ y in 𝓝 x, Nonempty (D.Transverse j y) := by
  filter_upwards [T.near,(T.chart.continuousAt T.mem).snd.norm.eventually
    (gt_mem_nhds T.lt)] with y hy h
  exact ⟨⟨⟨T.n,T.chart,hy.1,T.sub,T.hol,T.last,T.punctured⟩,T.radius,h,hy.2.2⟩⟩

theorem Coordinates.eventually_transverse (C : D.Coordinates j x) (h : D.w j (D.z x) = 0) :
    ∀ᶠ y in 𝓝 x, Nonempty (D.Transverse j y) := by
  obtain ⟨T⟩ := C.on_axis h
  exact T.eventually_transverse

theorem transverse_near (h : ∀ j ∈ D.active, Nonempty (D.Coordinates j x))
    (hz : ∀ j ∈ D.active, D.w j (D.z x) = 0) :
    ∀ᶠ y in 𝓝 x, ∀ j ∈ D.active, Nonempty (D.Transverse j y) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j : ↥D.active, Nonempty (D.Transverse j y) :=
    Filter.eventually_all.mpr (fun j =>
      (Classical.choice (h j j.property)).eventually_transverse (hz j j.property))
  exact he.mono fun _ hy j hj => hy ⟨j,hj⟩

end
end KT3.LaurentFamily.AdaptedLaurent
#print axioms KT3.LaurentFamily.AdaptedLaurent.coordinates_of_chart
#print axioms KT3.LaurentFamily.AdaptedLaurent.Transverse.eventually_transverse
#print axioms KT3.LaurentFamily.AdaptedLaurent.Coordinates.eventually_transverse
#print axioms KT3.LaurentFamily.AdaptedLaurent.transverse_near
