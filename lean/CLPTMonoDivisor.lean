import CLPTMonoOrder

/-! # Lifting a family of local pole representatives along the hypersurface -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry KT3.IdealSequence
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

open HolBundle AnalyticGeometry AnalyticGeometry.Potentials.FlatLines KT3.LaurentFamily

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    [T2Space X] [SecondCountableTopology X] {q d : ℕ}

/-- A comparison of numerators through degree d suffices. The indices
run through points of the hypersurface and no cover of its complement
is required as input. -/
theorem divisor_of_jets (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {F : HolBundle.Object AX 1} (hf : HasFlatStructure F) (hd : 0 < d)
    (hz : Subsingleton (Serre.Group AX (K F.sheaf (sheaf i)) 1))
    (W : Y → Opens X) (e : ∀ j, Frame F.sheaf (W j)) (b : ∀ j, Frame (sheaf i) (W j))
    (s : ∀ j, sec (PoleTensor.twist F.sheaf (sheaf i) d) (W j))
    (hw : ∀ j, i.val.base j ∈ W j)
    (hn : ∀ j, read (PoleTensor.frame (rank_one hi bx by').finite (e j) (b j) d)
      (s j) (i.val.base j) ≠ 0)
    (ho : let c := fun j => PoleTensor.frame (rank_one hi bx by').finite (e j) (b j) d
          ∀ j k p, i.val.base p ∈ W j → i.val.base p ∈ W k →
            Jet.Order AX (i.val.base p) (Atlas.extend (eqn (b j))) (d+1)
              (fun x => read (c j) (s j) x - ratio (c j) (c k) x * read (c k) (s k) x)) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  have hI : Modules.Invertible (sheaf i) := rank_one hi bx by'
  let c := fun j => PoleTensor.frame hI.finite (e j) (b j) d
  let f := inclusion hI.finite F.sheaf d
  let : Mono f := inclusion_mono hI F.rank d
  refine divisor_of_lift hi bx by' hf hd f hz (inclusion_off hi hI F.rank d) s ?_ ?_
  · intro j k p hj hk
    exact inclusion_of_order hI.finite (e j) (b j) d (c k) (s j) (s k) hj hk (ho j k p hj hk)
  intro p
  refine ⟨p,c p,hw p,?_,fun T h hp z => inclusion_zero hI.finite (e p) (b p) d h p hp z⟩
  let t : AX.Ring (W p) := val (c p) le_rfl (s p)
  let x : W p := ⟨i.val.base p,hw p⟩
  exact ne_of_eq_of_ne ((Atlas.value t x).trans (Atlas.extend_eq t x).symm) (hn p)

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.divisor_of_jets
