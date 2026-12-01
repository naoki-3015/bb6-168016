(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74bm. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind42s Grind42g38.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE74bm : forall w,
  hsteps (HB [21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 13923855 1 3 (repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 69446093 1 111044479 ((82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rbm1.
  rewrite S74rbm2.
  (* step 1842: M pop12 (55522238,) *)
  apply (pop12 55522238 [21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 13923855 3 ((82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rbm3.
Qed.

(* CASCADE74bn: steps 1843-1848 of the CASCADE74 chain. *)
