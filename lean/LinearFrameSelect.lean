import LinearFrameNear

/-! # Extending the normalization from the axis in each product -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


namespace Cover

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : Cover D n U)

/-- Select local flat frames over the axis with a finite collection of
indices. A chart selected at a nearby base point may change, but it
still contains the point where the germ is being tested. -/
theorem select_parallel (E : D.Reframe) (h : E.ParallelX) :
    ∃ u : J → X → H r, ∀ j p, p ∈ U j →
      ∀ c, i.val.base p ∈ E.G c →
      ∀ᶠ x in 𝓝 (i.val.base p), u j x = E.phase (P.g j) c p • E.atlas.w c x := by
  let W (a : Y) := FlatIdeal.pre i (E.G a)
  have cov : iSup W = ⊤ := top_unique fun y _ => Opens.mem_iSup.mpr ⟨y,E.center y⟩
  obtain ⟨Q⟩ := FiberExpansion.Overlap.shrink cov
  let := Q.finite
  choose k hk using Q.member
  let base (j : J) (x : X) := ((P.chart j).toProd x).1
  refine ⟨fun j x =>
    let p := base j x
    let a := Q.tag (k p)
    E.phase (P.g j) a p • E.atlas.w a x,?_⟩
  intro j p hp c hc
  have ht : Tendsto (base j) (𝓝 (i.val.base p)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp ((P.chart j).to_tendsto hp)
  have hu : ∀ᶠ x in 𝓝 (i.val.base p), ∀ l : Q.Index, base j x ∈ Q.patch l →
      E.phase (P.g j) (Q.tag l) (base j x) • E.atlas.w (Q.tag l) x =
      E.phase (P.g j) c p • E.atlas.w c x := by
    apply eventually_all.mpr
    intro l
    by_cases hl : p ∈ closure (Q.patch l : Set Y)
    · have hq : i.val.base p ∈ E.G (Q.tag l) := Q.small l hl
      filter_upwards [ht.eventually (E.phase_const (P.sub j p hp) hq),
        E.near_change h (P.sub j p hp) hq hc] with x he hf _
      rw [he]
      exact hf
    · filter_upwards [ht.eventually (isClosed_closure.isOpen_compl.eventually_mem hl)]
        with x hx ht'
      exact False.elim (hx (subset_closure ht'))
  filter_upwards [hu] with x hx using hx _ (hk (base j x))

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.select_parallel
