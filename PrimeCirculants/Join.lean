module

public import PrimeCirculants.Transitive

@[expose] public section

namespace PrimeCirculants
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n k : ℕ}

/-- The complete join of two copies of the same graph. -/
def joinCopies (G : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj x y := x.2 ≠ y.2 ∨ G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.elim (fun ne => .inl ne.symm) (fun e => .inr e.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun ne => ne rfl) (fun e => e.ne rfl)⟩

/-- The graph on the colors of an optimal coloring, with edges induced by the edges of
the original graph, is complete. -/
private lemma optimal_color_graph (C : G.Coloring (Fin n)) (chi : G.chromaticNumber = ↑n) :
    G.map C = ⊤ := by
  apply eq_top_of_chromaticNumber_eq_card
  apply le_antisymm chromaticNumber_le_card
  simpa only [Fintype.card_fin, ← chi] using
    (chromaticNumber_mono_of_hom (Hom.map C G (fun h => C.valid h)))

/-- Every color contributes two branches. For a singleton color these are the two
copies of its vertex. For every other color take vertical edges over two representatives. -/
private theorem join_model (C : G.Coloring (Fin n)) (chi : G.chromaticNumber = ↑n)
    (le : k ≤ n*2) : Nonempty (ShallowModel (joinCopies G) k) := by
  classical
  have sur := (le_chromaticNumber_iff_forall_surjective.mp chi.ge) C
  have reps (i : Fin n) : ∃ x y, C x = i ∧ C y = i ∧ (x = y → ∀ z, C z = i → z = x) := by
    obtain ⟨x,hx⟩ := sur i
    by_cases other : ∃ y, C y = i ∧ y ≠ x
    · obtain ⟨y,hy,ne⟩ := other
      exact ⟨x,y,hx,hy,fun eq => (ne eq.symm).elim⟩
    · exact ⟨x,x,hx,hx,fun _ z hz => by_contra fun ne => other ⟨z,hz,ne⟩⟩
  choose x y cx cy unique using reps
  let rep (i : Fin n) (b : Fin 2) := if b = 0 then x i else y i
  have color (i b) : C (rep i b) = i := by simp [rep,apply_ite C,cx,cy]
  have single (i b) (h : x i = y i) : rep i b = x i := by simp [rep,← h]
  let B (i : Fin n) (b : Fin 2) : Finset (V × Fin 2) :=
    if x i = y i then {(rep i b,b)} else {(rep i b,0), (rep i b,1)}
  have cases2 (a : Fin 2) : a = 0 ∨ a = 1 := by omega
  have mem (i b) (z : V × Fin 2) :
      z ∈ B i b ↔ z.1 = rep i b ∧ (x i = y i → z.2 = b) := by
    rcases z with ⟨v,a⟩
    rcases cases2 a with rfl|rfl <;> by_cases h : x i = y i <;> simp [B,h,Prod.ext_iff]
  let f (i : Fin k) : Fin n × Fin 2 := finProdFinEquiv.symm (i.castLE le)
  have inj : Function.Injective f := finProdFinEquiv.symm.injective.comp (Fin.castLE_injective le)
  refine ⟨⟨fun t => B (f t).1 (f t).2, ?_, ?_, ?_, ?_⟩⟩
  · intro t
    simp only [B]
    split
    · simp
    · exact card_le_two
  · intro t
    let i := (f t).1
    let b := (f t).2
    change ((joinCopies G).induce (B i b : Set _)).Connected
    by_cases h : x i = y i
    · rw [show B i b = {(rep i b,b)} by simp [B,h]]
      exact single_connected _ _
    · rw [show B i b = {(rep i b,0), (rep i b,1)} by simp [B,h]]
      exact pair_connected (G := joinCopies G) (Or.inl (by decide : (0 : Fin 2) ≠ 1))
  · intro t u ne
    apply Finset.disjoint_left.mpr
    intro z ht hu
    have l := (mem _ _ _).mp ht
    have r := (mem _ _ _).mp hu
    have ce : (f t).1 = (f u).1 :=
      (color _ _).symm.trans ((congrArg C (l.1.symm.trans r.1)).trans (color _ _))
    apply ne
    apply inj
    apply Prod.ext ce
    by_cases s : x (f u).1 = y (f u).1
    · exact (l.2 (ce ▸ s)).symm.trans (r.2 s)
    · have eq := l.1.symm.trans r.1
      rw [ce] at eq
      rcases cases2 (f t).2 with a|a <;> rcases cases2 (f u).2 with b|b <;>
        simp_all [rep]
  · intro t u ne
    let i := (f t).1
    let j := (f u).1
    let a := (f t).2
    let b := (f u).2
    have left (v : Fin 2) (h : x i = y i → v = a) :
        (rep i a,v) ∈ B i a := (mem _ _ _).mpr ⟨rfl,h⟩
    have right (v : Fin 2) (h : x j = y j → v = b) :
        (rep j b,v) ∈ B j b := (mem _ _ _).mpr ⟨rfl,h⟩
    by_cases sides : a = b
    · have ij : i ≠ j := fun h => ne (inj (Prod.ext h sides))
      obtain ⟨d,hd⟩ : ∃ d : Fin 2, d ≠ a := by
        rcases cases2 a with e|e <;> rw [e]
        · exact ⟨1,by decide⟩
        · exact ⟨0,by decide⟩
      by_cases si : x i = y i
      · by_cases sj : x j = y j
        · have edge : (G.map C).Adj i j := by rw [optimal_color_graph C chi]; exact ij
          obtain ⟨v,w,adj,cv,cw⟩ := ((map_adj' _ _ _ _).mp edge).2
          rw [unique i si v cv, unique j sj w cw, ← single i a si, ← single j b sj] at adj
          exact ⟨_,left a (fun _ => rfl),_,right b (fun _ => rfl),Or.inr adj⟩
        · exact ⟨_,left a (fun _ => rfl),_,right d (fun h => (sj h).elim),Or.inl hd.symm⟩
      · exact ⟨_,left d (fun h => (si h).elim),_,right b (fun _ => rfl),Or.inl (sides ▸ hd)⟩
    · exact ⟨_,left a (fun _ => rfl),_,right b (fun _ => rfl),Or.inl sides⟩

/-- The complete join of two isomorphic finite graphs has a clique minor of chromatic
order with at most two vertices per branch. -/
theorem join_copies_hadwiger [Fintype V] (G : SimpleGraph V) :
    ∃ k : ℕ, (joinCopies G).chromaticNumber = ↑k ∧ Nonempty (ShallowModel (joinCopies G) k) := by
  let n := G.chromaticNumber.toNat
  have baseFinite := (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have chi : G.chromaticNumber = ↑n := (ENat.natCast_toNat baseFinite).symm
  obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype G
  let c : (joinCopies G).Coloring (Fin n × Fin 2) :=
    Coloring.mk (fun x => (C x.1,x.2)) fun h eq =>
      h.elim (fun ne => ne (congrArg (Prod.snd : Fin n × Fin 2 → Fin 2) eq))
        (fun adj => C.valid adj (congrArg Prod.fst eq))
  have bound : (joinCopies G).chromaticNumber ≤ ↑(n*2) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using c.colorable.chromaticNumber_le
  exact ⟨_,(ENat.natCast_toNat (bound.trans_lt (ENat.natCast_lt_top _)).ne).symm,
    join_model C chi (ENat.toNat_le_of_le_natCast bound)⟩

end PrimeCirculants
