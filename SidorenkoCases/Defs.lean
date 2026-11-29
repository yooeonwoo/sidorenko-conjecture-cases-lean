/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-- The number of graph homomorphisms `H → G`, as a natural number. For finite vertex
types this is just the cardinality of the `Hom` type. -/
noncomputable def homCount [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  Fintype.card (H →g G)

/-- The **homomorphism density** `t(H, G)` of a simple graph `H` in a simple graph `G` with
finite vertex sets is `#Hom(H, G) / |V(G)|^{|V(H)|}`. -/
noncomputable def homDensity [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ :=
  (homCount H G : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end SimpleGraph

open Finset SimpleGraph

namespace SidorenkoConjecture

lemma homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homCount (completeGraph (Fin 2)) G = 2 * #G.edgeFinset := by
  unfold homCount
  rw [← G.dart_card_eq_twice_card_edges]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun f =>
        ⟨(f 0, f 1), f.map_adj (by decide : (completeGraph (Fin 2)).Adj 0 1)⟩
      invFun := fun d =>
        { toFun := fun i => if i = 0 then d.fst else d.snd
          map_rel' := fun {a b} hab => by
            simp only [completeGraph, top_adj] at hab
            fin_cases a <;> fin_cases b
            · simp at hab
            · exact d.adj
            · exact d.adj.symm
            · simp at hab }
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun d => by cases d; rfl }

lemma edgeCount_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : H.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  induction e with
  | h u v =>
    rw [mem_edgeSet] at he
    exact H.ne_of_adj he (Subsingleton.elim u v)

lemma homCount_eq_of_subsingleton {V W : Type*} [Fintype V] [Fintype W]
    [Subsingleton V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] :
    homCount H G = (Fintype.card W) ^ (Fintype.card V) := by
  unfold homCount
  rw [← Fintype.card_fun]
  refine Fintype.card_congr
    { toFun := fun f => (f : V → W)
      invFun := fun f =>
        { toFun := f
          map_rel' := fun {u v} huv => (H.ne_of_adj huv (Subsingleton.elim u v)).elim }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sidorenko_tree_subsingleton {V W : Type} [Fintype V] [Fintype W]
    [Subsingleton V] [DecidableEq V] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^ (H.edgeFinset.card) ≤ homDensity H G := by
  rw [edgeCount_eq_zero_of_subsingleton H, pow_zero]
  have hWpos : 0 < Fintype.card W := Fintype.card_pos
  have hWpow : (0 : ℝ) < (Fintype.card W : ℝ) ^ Fintype.card V :=
    pow_pos (by exact_mod_cast hWpos) _
  rw [homDensity, homCount_eq_of_subsingleton H G]
  push_cast
  rw [div_self (ne_of_gt hWpow)]

end SidorenkoConjecture
