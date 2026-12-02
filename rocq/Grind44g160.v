(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76iv. *)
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
               Grind44s Grind44g159.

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

Lemma CASCADE76iv : forall w,
  hsteps (HB [2278712; 707935; 367664; 35137; 5553; 2850; 111; 20; 0] 4062630 1 7123583 (repeat (1, 2) 19089032 ++ (263834775, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [2278712; 707935; 367664; 35137; 5553; 2850; 111; 20; 0] 23151662 1 45301647 ((263834775, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  rewrite S76riv1.
  rewrite S76riv2.
  (* step 7017: M pop12 (19089032,) *)
  apply (pop12 19089032 [2278712; 707935; 367664; 35137; 5553; 2850; 111; 20; 0] 4062630 7123583 ((263834775, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); exact S76riv3.
Qed.

(* CASCADE76iw: steps 7018-7031 of the CASCADE76 chain. *)
