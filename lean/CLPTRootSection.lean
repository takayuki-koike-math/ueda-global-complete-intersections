import CLPTRootFrame

/-! # A unit leading pole gives the flat divisor line -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}


open AnalyticGeometry KT3.IdealSequence KT3.LaurentFamily
variable {I : Modules.Mod AX.object.space.toRingedSpace}
    {U : Opens X} {d : ℕ}

/-- A global section, tested along the subspace in any one local frame at each point. -/
def NonzeroAlong (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Frame.sec M ⊤) : Prop :=
  ∀ p : Y, ∃ (U : Opens X) (e : Frame M U), i.val.base p ∈ U ∧
    components (fun _ : Fin 1 => s) e (i.val.base p) 0 ≠ 0

theorem NonzeroAlong.in_frame {s : Frame.sec M ⊤} (h : NonzeroAlong i s)
    (a : Frame M U) (hp : i.val.base p ∈ U) :
    components (fun _ : Fin 1 => s) a (i.val.base p) 0 ≠ 0 := by
  obtain ⟨V,e,hv,hn⟩ := h p
  rw [components_change _ a e hp hv,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (ratio_ne a e hp hv) hn


/-- It suffices to match the local numerator modulo the functions
vanishing along the embedded subspace. The comparison open may be smaller
than the domain carrying the representative. -/
theorem nonzeroAlong_of_local {s : Frame.sec M ⊤}
    (h : ∀ p : Y, ∃ (U : Opens X) (e : Frame M U) (t : sec M U) (W : Opens X)
        (k : W ≤ U) (hp : i.val.base p ∈ W),
      AX.object.value (U := U) ⟨i.val.base p,k hp⟩ (val e le_rfl t) ≠ 0 ∧
      AX.object.value (U := W) ⟨i.val.base p,hp⟩
        (val e k (resM le_top s - resM k t)) = 0) :
    NonzeroAlong i s := by
  intro p
  obtain ⟨U,e,t,W,k,hp,hn,he⟩ := h p
  let z : W := ⟨i.val.base p,hp⟩
  refine ⟨U,e,k hp,?_⟩
  rw [map_sub,map_sub,val_res e le_rfl k t] at he
  exact ne_of_eq_of_ne ((components_val (fun _ : Fin 1 => s) e k z 0).trans
    ((sub_eq_zero.mp he).trans (AX.object.value_res k (val e le_rfl t) z))) hn

theorem flat_of_pole_section (hI : Modules.Invertible I)
    (hf : SpaceBundle.Flat.definition_2_123 AX.object M 1)
    (hd : 0 < d) (Q : Frame.sec (PoleTensor.twist M I d) ⊤)
    (hQ : NonzeroAlong i Q) : FlatNear i I := by
  obtain ⟨G,e,a,hg,hu⟩ := unit_near_pole (i := i) hf hI
  let c := fun p => PoleTensor.frame hI.finite (e p) (a p) d
  let v := fun _ : Fin 1 => Q
  refine flat_of_inverse_powers hd G a (fun p x => components v (c p) x 0) hg ?_
    (fun p => hQ.in_frame (c p) (hg p)) ?_
  · intro p z hz
    exact Atlas.extend_good (A := AX) (W := G p)
      (val (c p) le_rfl (resM le_top Q)) hz
  intro p q z hp hq
  rw [components_change v (c q) (c p) hq hp,Pi.smul_apply,smul_eq_mul,norm_mul]
  unfold c
  rw [pole_ratio _ _ _ _ _ _ hq hp,norm_mul,hu q p z hq hp,one_mul]

variable [T2Space X] [SecondCountableTopology X] {q : ℕ}

theorem divisor_of_section (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {F : HolBundle.Object AX 1} (hf : HasFlatStructure F) (hd : 0 < d)
    (Q : Frame.sec (PoleTensor.twist F.sheaf (sheaf i) d) ⊤)
    (hQ : NonzeroAlong i Q) : FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  apply FlatNear.dual
  apply (FlatNear.iso i (rank_one hi bx by') (idealLine hi bx by').rank
    ⟨idealLineIso hi bx by'⟩).mp
  exact flat_of_pole_section (rank_one hi bx by') hf hd Q hQ

end
end KT3.CI
#print axioms KT3.CI.NonzeroAlong.in_frame
#print axioms KT3.CI.nonzeroAlong_of_local
#print axioms KT3.CI.flat_of_pole_section
#print axioms KT3.CI.divisor_of_section
