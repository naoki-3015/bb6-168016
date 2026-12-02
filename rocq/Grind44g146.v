(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76ib. *)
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
               Grind44e297 Grind44e302 Grind44g145.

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

Lemma CASCADE76ib : forall w,
  hsteps (HB [153913; 16383; 2663; 481; 91; 57; 5] 304789 1 254896 ((1, 1) :: repeat (1, 2) 888208 ++ (1641696, 2) :: (1, 1) :: repeat (1, 2) 9544514 ++ (302012841, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [153913; 16383; 2663; 481; 91; 57; 5] 304790 1 254897 (repeat (1, 2) 888208 ++ (1641696, 2) :: (1, 1) :: repeat (1, 2) 9544514 ++ (302012841, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  (* step 6526: P POP *)
  rewrite NUM76X935.
  rewrite NUM76X936.
  apply (sPOP1 [153913; 16383; 2663; 481; 91; 57; 5] 304789 254896 (repeat (1, 2) 888208 ++ (1641696, 2) :: (1, 1) :: repeat (1, 2) 9544514 ++ (302012841, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76ic: steps 6527-6527 of the CASCADE76 chain. *)
