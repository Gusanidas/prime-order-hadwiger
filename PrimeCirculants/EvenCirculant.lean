module

public import PrimeCirculants.EvenStep
public import PrimeCirculants.Join
public import PrimeCirculants.Parity

@[expose] public section

namespace PrimeCirculants
open SimpleGraph Finset

private def restrictModel {A : Type} {G : SimpleGraph A} {k m : ℕ}
    (M : ShallowModel G m) (h : k ≤ m) : ShallowModel G k where
  branch i := M.branch (i.castLE h)
  small _ := M.small _
  connected _ := M.connected _
  disjoint _ _ ne := M.disjoint _ _ ((Fin.castLE_injective h).ne ne)
  touch _ _ ne := M.touch _ _ ((Fin.castLE_injective h).ne ne)

private lemma of_colorable_model {A : Type} {G : SimpleGraph A} {m : ℕ}
    (color : G.Colorable m) (model : Nonempty (ShallowModel G m)) :
    ∃ k : ℕ, G.chromaticNumber = ↑k ∧ Nonempty (ShallowModel G k) := by
  have le := color.chromaticNumber_le
  exact ⟨_,(ENat.natCast_toNat (le.trans_lt (ENat.natCast_lt_top _)).ne).symm,
    model.map (fun M => restrictModel M (ENat.toNat_le_of_le_natCast le))⟩

section
variable {A : Type} [AddCommGroup A] (π : A →+ ZMod 2) (t : A) (ht : π t = 1)

/-- The two fibres of a parity homomorphism, with the second obtained by translating by t. -/
private def layerVertex (z : π.ker × Fin 2) : A := z.1 + z.2.val • t

include ht in
private lemma layerParity (z : π.ker × Fin 2) : π (layerVertex π t z) = z.2 := by
  obtain ⟨u,b⟩ := z
  have hu : π u = 0 := u.property
  fin_cases b <;> simp [layerVertex, hu, ht] <;> rfl

private noncomputable def parityLayers : (π.ker × Fin 2) ≃ A :=
  Equiv.ofBijective (layerVertex π t) (by
    constructor
    · rintro ⟨u,a⟩ ⟨v,b⟩ eq
      have ab : a = b := (layerParity π t ht (u,a)).symm.trans
        ((congrArg π eq).trans (layerParity π t ht (v,b)))
      subst b
      exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
    · intro x
      let b : Fin 2 := π x
      have hb : π (x - b.val • t) = 0 := by
        rw [map_sub, map_nsmul, ht]
        change π x - (π x).val • (1 : ZMod 2) = 0
        simp
      exact ⟨(⟨x - b.val • t,hb⟩,b),sub_add_cancel _ _⟩)

end

/-- The index-two argument for finite abelian groups. Every element of the kernel must
have a half of even order. For cyclic groups of even order this is automatic. -/
theorem index_two_hadwiger {A : Type} [AddCommGroup A] [Fintype A]
    {G : SimpleGraph A} (c : Circulant G) (al : G.indepNum ≤ 2)
    (π : A →+ ZMod 2) (t : A) (ht : π t = 1)
    (half : ∀ s, π s = 0 → ∃ d, d + d = s ∧ Even (addOrderOf d)) :
    ∃ k : ℕ, G.chromaticNumber = ↑k ∧ Nonempty (ShallowModel G k) := by
  classical
  let e := parityLayers π t ht
  let : Fintype π.ker := Fintype.ofFinite _
  have size := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin] at size
  by_cases cross : ∃ s, Missing G s ∧ π s ≠ 0
  · obtain ⟨s, hs, odd⟩ := cross
    apply of_colorable_model (colorable_of_even_missing_step c (even_order_of_odd_step π s odd) hs)
    by_cases internal : ∃ v, Missing G v ∧ π v = 0
    · obtain ⟨v,hv,hπ⟩ := internal
      obtain ⟨d,rfl,hd⟩ := half v hπ
      exact ⟨(even_step_model c al hd hv).choose⟩
    · let f := (Fintype.equivFinOfCardEq (α := π.ker) (show _ = Fintype.card A / 2 by omega)).symm
      have clique (i j) (ne : i ≠ j) : G.Adj (f i : A) (f j : A) := by
        apply adj_of_not_missing c (fun eq => ne (f.injective (Subtype.ext eq)))
        exact fun h => internal ⟨_,h,by rw [map_sub, (f i).property, (f j).property, sub_zero]⟩
      exact ⟨⟨fun i => {(f i : A)}, fun i => by simp, fun i => single_connected G _,
        fun i j ne => disjoint_singleton.mpr (clique i j ne).ne,
        fun i j ne => ⟨_,mem_singleton_self _,_,mem_singleton_self _,clique i j ne⟩⟩⟩
  · let F := G.comap (fun u : π.ker => (u : A))
    have iso : joinCopies F ≃g G := {
      toEquiv := e
      map_rel_iff' := by
        rintro ⟨u,a⟩ ⟨v,b⟩
        change G.Adj ((u : A) + a.val • t) ((v : A) + b.val • t) ↔ a ≠ b ∨ G.Adj u v
        by_cases ab : a = b
        · subst b
          simp only [ne_self_iff_false, false_or]
          rw [c, c (u : A) (v : A), add_sub_add_right_eq_sub]
        · have unequal : π (layerVertex π t (u,a)) ≠ π (layerVertex π t (v,b)) :=
            fun eq => ab ((layerParity π t ht (u,a)).symm.trans (eq.trans (layerParity π t ht (v,b))))
          exact iff_of_true (adj_of_not_missing c (fun eq => unequal (congrArg π eq))
            (fun h => cross ⟨_,h,by rw [map_sub]; exact sub_ne_zero.mpr unequal.symm⟩)) (Or.inl ab) }
    obtain ⟨k,hk,⟨M⟩⟩ := join_copies_hadwiger F
    exact ⟨k,(chromaticNumber_congr iso).symm.trans hk,⟨M.transport iso⟩⟩

/-- Shallow Hadwiger for circulants of every positive even order. -/
theorem even_circulant_hadwiger {n : ℕ} [NeZero n] (hn : Even n)
    {G : SimpleGraph (ZMod n)} (c : Circulant G) (al : G.indepNum ≤ 2) :
    ∃ k : ℕ, G.chromaticNumber = ↑k ∧ Nonempty (ShallowModel G k) :=
  index_two_hadwiger c al (parityMap hn).toAddMonoidHom 1 (map_one (parityMap hn))
    (exists_even_order_half hn)

/-- Version for Mathlib's undirected circulant graph with arbitrary jumps. -/
theorem even_circulant_graph_hadwiger {n : ℕ} [NeZero n] (hn : Even n) (s : Set (ZMod n))
    (al : (circulantGraph s).indepNum ≤ 2) :
    ∃ k : ℕ, (circulantGraph s).chromaticNumber = ↑k ∧
      Nonempty (ShallowModel (circulantGraph s) k) :=
  even_circulant_hadwiger hn (circulant_jumps s) al

end PrimeCirculants
