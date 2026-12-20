import ANNS.ChapterIII.NormalExpansion
import PrimitiveVanishing
import ActualPole

/-!
# Lemma 4.3 in adapted coordinates

Normal division is obtained from ANNS III.2.8(i). The coefficient test
uses the actual unitary cocycle and (4.1), not a separate vanishing axiom.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



namespace KT3.Primitive
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open Set
noncomputable section
variable {J : Type} {d : ℕ} (C : Charts J (H (d+1)))

theorem divide_adapted
    (axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
      C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j)) :
    Division C := by
  intro j g hg hz
  have aux (p : C.Y j) : ∃ u : H (d+1) → ℂ, AnalyticAt ℂ u p.val ∧
      ∀ᶠ z in 𝓝 p.val, g z = C.w j z * u z := by
    obtain ⟨f,hf,he⟩ := Slice.normal_expansion (m := d) (r := 1) (hg p p.property)
      (by
        filter_upwards [axis j p p.property] with z h
        exact fun h0 => hz z (h.2 h0))
    refine ⟨f 0,hf 0,?_⟩
    filter_upwards [axis j p p.property,he] with z h h'
    rw [h',Fin.sum_univ_one,h.1,mul_comm]
  choose u hu he using aux
  let v (x : H (d+1)) := if h : x ∈ C.Y j then u ⟨x,h⟩ x else g x / C.w j x
  have same (p : C.Y j) : v =ᶠ[𝓝 p.val] u p := by
    filter_upwards [(hu p).eventually_analyticAt,eventually_eventually_nhds.mpr (he p),
      he p,axis j p p.property] with y hy near eq ay
    unfold v
    split
    · rename_i h
      let q : C.Y j := ⟨y,h⟩
      let := C.dense j y h
      apply tendsto_nhds_unique_of_eventuallyEq
        ((hu q).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x | C.w j x ≠ 0})))
        (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [(he q).filter_mono nhdsWithin_le_nhds,
        near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x h1 h2 hn
      exact mul_left_cancel₀ hn (h1.symm.trans h2)
    · rename_i h
      have ny : C.w j y ≠ 0 := by
        intro hw
        apply h
        apply ay.2
        ext i
        fin_cases i
        exact ay.1.symm.trans hw
      rw [eq,mul_comm,mul_div_cancel_right₀ _ ny]
  refine ⟨v,fun p hp => (hu ⟨p,hp⟩).congr (same ⟨p,hp⟩).symm,?_⟩
  intro p hp
  filter_upwards [same ⟨p,hp⟩,he ⟨p,hp⟩] with x hx hq
  rw [hx,hq]

variable {Y : TopCat.{0}} {A : Atlas Y} {U : J → Opens Y} {N : Edges U Torus}

/-- Change of coordinates between the hypersurface charts and the base
atlas. Only the restriction to the zero section is used. -/
structure Coordinates (A : Atlas Y) (U : J → Opens Y) (N : Edges U Torus) where
  z : J → Y → H (d+1)
  inside : ∀ j p, p ∈ U j → z j p ∈ C.Y j
  onto : ∀ j x, x ∈ C.Y j → ∃ p ∈ U j, z j p = x
  analytic : ∀ j p, p ∈ U j →
    AnalyticAt ℂ (z j ∘ (A.chart p).e.symm) ((A.chart p).e p)
  overlap : ∀ j k p, p ∈ U j → p ∈ U k → z j p ∈ C.overlap j k
  change : ∀ j k p, p ∈ U j → p ∈ U k → C.change j k (z j p) = z k p
  normal : ∀ j k p, p ∈ U j → p ∈ U k → C.ratio j k (z j p) = (transition N j k p)⁻¹

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

theorem no_sections_of_coordinates (D : Coordinates C A U N) (hu : iSup U = ⊤)
    (hN : Cech.Closed N) {G : Type} [AddCommGroup G]
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf hu N hN) :
    NoSections C := by
  intro m hm f hf hsec
  have hh : UedaEstimate.Hol A U (fun j => f j ∘ D.z j) := by
    intro j p hp
    have he := (A.chart p).e.left_inv (A.mem p)
    have hv := hf j _ (D.inside j p hp)
    have h : AnalyticAt ℂ (f j) ((D.z j ∘ (A.chart p).e.symm) ((A.chart p).e p)) := by
      rw [Function.comp_apply,he]
      exact hv
    exact h.comp (D.analytic j p hp)
  intro j x hx
  obtain ⟨p,hp,rfl⟩ := D.onto j x hx
  refine Leading.negative_no_sections A hu hN restrict noExt hm hh ?_ j p hp
  intro i k y hi hk
  have h := hsec i k _ (D.overlap i k y hi hk)
  rw [D.change i k y hi hk,D.normal i k y hi hk] at h
  exact h.symm

end
end KT3.Primitive
#print axioms KT3.Primitive.divide_adapted
#print axioms KT3.Primitive.no_sections_of_coordinates
