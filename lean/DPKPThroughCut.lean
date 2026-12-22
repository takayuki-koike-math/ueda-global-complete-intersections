import DPKPThroughSystem

/-! # §2.2. A smooth auxiliary divisor through a prescribed point -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] {n : ℕ}

/-- A jet prescribes smoothness at the fixed point. Two-point interpolation
shows that Bertini applies at every other point. -/
theorem through_regular (b : T.A.Pure (n+2)) (h : Interpolates T.L) (p : T.X) :
    ∃ t : sec T.L.sheaf ⊤, p ∈ Strict.zeroSet (fun _ : Fin 1 => t) 0 ∧
      ∀ q, RegularAt b (fun _ : Fin 1 => t) q := by
  obtain ⟨i,hi⟩ := T.L.data.cover p
  let e := T.L.data.localFrame i
  obtain ⟨m,s,hs⟩ := through_system p i
  obtain ⟨t,ht,ht'⟩ := through_jet b h hi
  obtain ⟨c,hc⟩ := (hs t).mp ht
  have hA : (fun _ : Fin 1 => c) ∈ goodOn b s 1 {p} := by
    have eq : combine s (fun _ : Fin 1 => c) = fun _ : Fin 1 => t := funext fun _ => hc.symm
    rintro q rfl
    rw [eq]
    exact ht'
  have hd := dense_of_mem_residual (isMeagre_iUnion (fun j => exceptional b s 1 j))
  obtain ⟨A,hK,ha⟩ := mem_closure_iff.mp (hd _) _ (open_goodOn b s 1 isCompact_singleton) hA
  refine ⟨combine s A 0,?_,fun q => ?_⟩
  · rw [Strict.zero_iff _ (Strict.sheafFrame T.L i) hi, through_value _ hi]
    exact (hs _).mpr ⟨A 0,rfl⟩
  have eq : (fun _ : Fin 1 => combine s A 0) = combine s A :=
    funext fun l => congrArg (combine s A) (Subsingleton.elim 0 l)
  rw [eq]
  by_cases hpq : p = q
  · exact hK q hpq.symm
  obtain ⟨j,hj⟩ := T.L.data.cover q
  let f := T.L.data.localFrame j
  obtain ⟨u,hu⟩ := h.pair hpq e f hi hj (0,1)
  have hp : evalFrame T.L e p (T.L.data.fromSheaf ⊤ u) = 0 := by
    rw [eval_section,← KodairaEmbedding.value_eq T.L e hi]
    exact congrArg Prod.fst hu
  have hq : components (fun _ : Fin 1 => u) (Strict.sheafFrame T.L j) q 0 = 1 := by
    rw [through_value _ hj, eval_section, ← KodairaEmbedding.value_eq T.L _ hj]
    exact congrArg Prod.snd hu
  have hn : ¬ ∀ l, q ∈ Strict.zeroSet s l := by
    intro hz
    obtain ⟨d,hd'⟩ := (hs u).mp hp
    rw [hd'] at hq
    change components (combine s (fun _ : Fin 1 => d)) (Strict.sheafFrame T.L j) q 0 = 1 at hq
    rw [combination s _ _ hj] at hq
    exact zero_ne_one ((Finset.sum_eq_zero fun l _ => by
      rw [(Strict.zero_iff s (Strict.sheafFrame T.L j) hj l).mp (hz l),mul_zero]).symm.trans hq)
  obtain ⟨l,hl⟩ := not_forall.mp hn
  have hg : A ∈ goodOn b s 1 (Strict.zeroSet s l)ᶜ :=
    Classical.byContradiction fun hn' => ha (mem_iUnion.mpr ⟨l,hn'⟩)
  exact hg q hl

variable [ConnectedSpace T.X]

private theorem through_interpolation (b : T.A.Pure (n+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (h : Interpolates T.L) (p : T.X) :
    ∃ S : Stage, ∃ C : Cut S T (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X ∧
      ∃ q : S.X, C.i.val.base q = p := by
  obtain ⟨t,hp,ht⟩ := through_regular b h p
  obtain ⟨S,C,he,_,h₂,hc,hs,hconn⟩ := regular_cut (n := n) b t ht g hg
  refine ⟨S,C,h₂,hc,hs,hconn,?_⟩
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank p
  apply C.zeros p W a hw
  rw [he]
  funext j
  rw [Subsingleton.elim j 0]
  exact hp W a hw

/-- Every sufficiently high power has a smooth connected divisor through
the chosen point, without requiring the fundamental system to be free. -/
theorem through_cut (b : T.A.Pure (n+2)) (g : T.L.data.Metric) (hg : g.IsPositive) (p : T.X) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ S : Stage, ∃ C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X ∧
      ∃ q : S.X, C.i.val.base q = p := by
  obtain ⟨d,hd⟩ := formula_191 T.L g hg
  refine ⟨d+1,fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    exact through_interpolation (T := ⟨T.X,T.A,Line.power T.L (k+1)⟩) b _
      (power_positive T.L g hg k) (hd _ (by omega)) p

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.through_regular
#print axioms KT3.CI.DP.Hilbert.through_cut
