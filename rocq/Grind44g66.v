(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76cu. *)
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
               Grind44s Grind44g65.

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

Lemma CASCADE76cu : forall w,
  hsteps (HB [119359518; 17955719; 9113342; 109481; 20567; 10500; 211; 111; 35; 20; 0] 169607746 1 232435987 (repeat (1, 2) 726590931 ++ (526411778, 2) :: (1, 1) :: repeat (1, 2) 21500505865 ++ (106079618503, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [119359518; 17955719; 9113342; 109481; 20567; 10500; 211; 111; 35; 20; 0] 896198677 1 1685617849 ((526411778, 2) :: (1, 1) :: repeat (1, 2) 21500505865 ++ (106079618503, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  rewrite S76rcu1.
  rewrite S76rcu2.
  (* step 2314: M pop12 (726590931,) *)
  apply (pop12 726590931 [119359518; 17955719; 9113342; 109481; 20567; 10500; 211; 111; 35; 20; 0] 169607746 232435987 ((526411778, 2) :: (1, 1) :: repeat (1, 2) 21500505865 ++ (106079618503, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); exact S76rcu3.
Qed.

(* CASCADE76cv: steps 2315-2321 of the CASCADE76 chain. *)
