module

public import PrimeCirculants.Model
public import PrimeCirculants.Graph

@[expose] public section

namespace PrimeCirculants
open SimpleGraph Finset

/-- Explicit clique-minor model. Each branch has at most two vertices.
Connectedness is that of the induced subgraph, and each two distinct
branches have an actual graph edge between them. -/
structure ShallowModel {V : Type} (G : SimpleGraph V) (n : ℕ) where
  branch : Fin n → Finset V
  small : ∀ i, (branch i).card ≤ 2
  connected : ∀ i, (G.induce (branch i : Set V)).Connected
  disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  touch : ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

lemma single_connected {V : Type} (G : SimpleGraph V) (x : V) :
    (G.induce (↑({x} : Finset V) : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, by simp⟩, ?_⟩
  rintro ⟨y,hy⟩
  simp at hy
  subst y
  exact .rfl

lemma pair_connected {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (e : G.Adj x y) : (G.induce (↑({x,y} : Finset V) : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, by simp⟩, ?_⟩
  rintro ⟨z,hz⟩
  simp at hz
  rcases hz with rfl | rfl
  · exact .rfl
  · exact (induce_adj.mpr e).reachable

variable {p : ℕ} [Fact p.Prime] {G : SimpleGraph (ZMod p)}

/-- A spanning model with exactly one singleton, at vertex zero. -/
def Tiling (G : SimpleGraph (ZMod p)) : Prop :=
  ∃ M : ShallowModel G (p/2+1), M.branch 0 = {0} ∧
    (∀ i : Fin (p/2), (M.branch i.succ).card = 2) ∧
    univ.biUnion M.branch = univ

private lemma build_tiling (odd : p%2 = 1) (x y : Fin (p/2) → ZMod p)
    (edge : ∀ i, G.Adj (x i) (y i))
    (nz : ∀ i z, Hit (x i) (y i) z → z ≠ 0)
    (single : ∀ i, ∃ z, Hit (x i) (y i) z ∧ G.Adj 0 z)
    (sep : ∀ i j z, Hit (x i) (y i) z → Hit (x j) (y j) z → i = j)
    (cross : ∀ i j, i ≠ j → ∃ u v, Hit (x i) (y i) u ∧ Hit (x j) (y j) v ∧ G.Adj u v) :
    Tiling G := by
  let B : Fin (p/2+1) → Finset (ZMod p) := Fin.cons {0} fun i => {x i,y i}
  have b0 : B 0 = {0} := Fin.cons_zero _ _
  have bs (i : Fin (p/2)) : B i.succ = {x i,y i} := Fin.cons_succ _ _ _
  have mem (i : Fin (p/2)) (z) : z ∈ B i.succ ↔ Hit (x i) (y i) z := by
    simp only [bs, mem_insert, mem_singleton, Hit]
  have cards (i : Fin (p/2)) : (B i.succ).card = 2 := by rw [bs, card_pair (edge i).ne]
  have disj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    simp only [Fin.forall_fin_succ, Finset.disjoint_left, b0, mem_singleton, mem]
    refine ⟨⟨fun ne => (ne rfl).elim, ?_⟩, ?_⟩
    · intro j _ z hz hj
      exact nz j z hj hz
    · intro i
      exact ⟨fun _ z hi hz => nz i z hi hz,
        fun j ne z hi hj => ne (congrArg Fin.succ (sep i j z hi hj))⟩
  have cover : univ.biUnion B = univ := by
    apply eq_univ_of_card
    rw [card_biUnion (fun i _ j _ ne => disj i j ne), Fin.sum_univ_succ, b0, card_singleton]
    simp only [cards, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ZMod.card]
    omega
  refine ⟨⟨B,?_,?_,disj,?_⟩,b0,cards,cover⟩
  · simp [Fin.forall_fin_succ,b0,cards]
  · simp only [Fin.forall_fin_succ]
    exact ⟨single_connected G 0,fun i => pair_connected (edge i)⟩
  · simp only [Fin.forall_fin_succ, b0, mem_singleton, mem]
    refine ⟨⟨fun ne => (ne rfl).elim, ?_⟩, ?_⟩
    · intro j _
      obtain ⟨z,hz,adj⟩ := single j
      exact ⟨0,rfl,z,hz,adj⟩
    · intro i
      constructor
      · intro _
        obtain ⟨z,hz,adj⟩ := single i
        exact ⟨z,hz,0,rfl,adj.symm⟩
      · intro j ne
        obtain ⟨a,b,ha,hb,adj⟩ := cross i j (fun eq => ne (congrArg Fin.succ eq))
        exact ⟨a,ha,b,hb,adj⟩

/-- Return to the original cyclic labelling by multiplying by the chosen step. -/
theorem tiling_of_pairs (c : Circulant G) (odd : p%2 = 1)
    {d : ZMod p} (nd : d ≠ 0) (P : Pairs (Scaled (Missing G) d)) : Tiling G := by
  have inj : Function.Injective (fun x => x*d) := fun _ _ e => mul_right_cancel₀ nd e
  have trans {a b : ZMod p} (ne : a ≠ b) (good : ¬ Scaled (Missing G) d (b-a)) :
      G.Adj (a*d) (b*d) :=
    adj_of_not_missing c (fun e => ne (inj e)) (by rwa [← sub_mul])
  have go {x y z : ZMod p} (hz : Hit x y z) : Hit (x*d) (y*d) (z*d) := by
    rcases hz with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have back {x y z : ZMod p} (hz : Hit (x*d) (y*d) z) :
      ∃ u, Hit x y u ∧ u*d = z := by
    rcases hz with e | e
    · exact ⟨_,Or.inl rfl,e.symm⟩
    · exact ⟨_,Or.inr rfl,e.symm⟩
  apply build_tiling odd (fun i => P.x i*d) (fun i => P.y i*d)
  · exact fun i => trans (P.edge i).1 (P.edge i).2
  · intro i z hz
    obtain ⟨u,hu,rfl⟩ := back hz
    exact mul_ne_zero (P.nz i u hu) nd
  · intro i
    obtain ⟨z,hz,good⟩ := P.single i
    exact ⟨_,go hz,adj_of_not_missing c (mul_ne_zero (P.nz i z hz) nd).symm
      (by simpa only [sub_zero, Scaled] using good)⟩
  · intro i j z hi hj
    obtain ⟨u,hu,rfl⟩ := back hi
    obtain ⟨v,hv,eq⟩ := back hj
    exact P.separate i j u hu (inj eq ▸ hv)
  · intro i j ne
    obtain ⟨a,b,ha,hb,good⟩ := P.meets i j
    have ab : a ≠ b := fun eq => ne (P.separate i j b (eq ▸ ha) hb)
    exact ⟨_,_,go ha,go hb,trans ab good⟩

end PrimeCirculants
