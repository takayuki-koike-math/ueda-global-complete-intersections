import CLPTLiftAlong
import CLPTRootSection

/-! # Lifting a nonvanishing principal coefficient and recovering the divisor line -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open Descent Descent.Frame
open KT3.IdealSequence KT3.LaurentFamily
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open scoped Classical
namespace KT3.CI.CLPT
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {K M : Serre.Coefficients AX}
    {J : Type} {U : J → Opens X}

/-- On the support the values in the indicated frames are independent
of the lift, as the subsheaf has zero image in each such fiber. -/
theorem lift_nonzero (hi : ClosedEmbedding.Presentation i)
    (f : K ⟶ M) [Mono f] (hz : Subsingleton (Serre.Group AX K 1))
    (off : OntoOff f (Set.range i.val.base))
    (s : ∀ j, sec M (U j))
    (he : ∀ j k (p : Y), i.val.base p ∈ U j → i.val.base p ∈ U k →
      ∃ (W : Opens X) (hj : W ≤ U j) (hk : W ≤ U k) (b : sec K W), i.val.base p ∈ W ∧
        f.val.app (op W) b = resM hj (s j) - resM hk (s k))
    (hn : ∀ p : Y, ∃ (j : J) (e : Frame M (U j)) (hp : i.val.base p ∈ U j),
      AX.object.value (U := U j) ⟨i.val.base p,hp⟩ (val e le_rfl (s j)) ≠ 0 ∧
      ∀ (W : Opens X) (h : W ≤ U j) (hw : i.val.base p ∈ W) (b : sec K W),
        AX.object.value (U := W) ⟨i.val.base p,hw⟩ (val e h (f.val.app (op W) b)) = 0) :
    ∃ S : sec M ⊤, NonzeroAlong i S := by
  have cover : ∀ x ∈ Set.range i.val.base, ∃ j, x ∈ U j := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨j,_,hp,_⟩ := hn p
    exact ⟨j,hp⟩
  have closed : IsClosed (Set.range (show Y → X from i.val.base)) := hi.closed.isClosed_range
  obtain ⟨S,hS⟩ := lift_along f hz closed off cover s (by
    rintro j k _ ⟨p,rfl⟩
    exact he j k p)
  refine ⟨S,nonzeroAlong_of_local ?_⟩
  intro p
  obtain ⟨j,e,hp,hv,hz'⟩ := hn p
  obtain ⟨b,hb⟩ := hS j
  refine ⟨U j,e,s j,U j,le_rfl,hp,hv,?_⟩
  have hs : resM le_rfl (s j) = s j := by
    change M.val.map (𝟙 (op (U j))) (s j) = s j
    rw [M.val.map_id]
    rfl
  have h := hz' (U j) le_rfl hp b
  rw [hb,map_sub,map_sub] at h
  rw [hs,map_sub,map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp h).symm

variable [T2Space X] [SecondCountableTopology X] {q d : ℕ}

/-- Apply the local lifting criterion to a flat line with poles of order d. -/
theorem divisor_of_lift (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {F : HolBundle.Object AX 1} (hf : HasFlatStructure F) (hd : 0 < d)
    (f : K ⟶ (PoleTensor.twist F.sheaf (sheaf i) d)) [Mono f] (hz : Subsingleton (Serre.Group AX K 1))
    (off : OntoOff f (Set.range i.val.base))
    (s : ∀ j, sec (PoleTensor.twist F.sheaf (sheaf i) d) (U j))
    (he : ∀ j k (p : Y), i.val.base p ∈ U j → i.val.base p ∈ U k →
      ∃ (W : Opens X) (hj : W ≤ U j) (hk : W ≤ U k) (b : sec K W), i.val.base p ∈ W ∧
        f.val.app (op W) b = resM hj (s j) - resM hk (s k))
    (hn : ∀ p : Y, ∃ (j : J) (e : Frame (PoleTensor.twist F.sheaf (sheaf i) d) (U j)) (hp : i.val.base p ∈ U j),
      AX.object.value (U := U j) ⟨i.val.base p,hp⟩ (val e le_rfl (s j)) ≠ 0 ∧
      ∀ (W : Opens X) (h : W ≤ U j) (hw : i.val.base p ∈ W) (b : sec K W),
        AX.object.value (U := W) ⟨i.val.base p,hw⟩ (val e h (f.val.app (op W) b)) = 0) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  obtain ⟨Q,hQ⟩ := lift_nonzero hi f hz off s he hn
  exact divisor_of_section hi bx by' hf hd Q hQ

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.lift_nonzero
#print axioms KT3.CI.CLPT.divisor_of_lift
