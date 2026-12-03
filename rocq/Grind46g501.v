(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78acv. *)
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
               Grind46s Grind46g500.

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

Lemma CASCADE78acv : forall w,
  hsteps (HB [6658736; 1408233; 320488; 60056; 6607; 2187; 1109; 321; 226; 48; 5] 9854526 1 3476824 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [6658736; 1408233; 320488; 60056; 6607; 2187; 1109; 321; 226; 48; 5] 9854527 1 3476826 ((1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78racv1.
  rewrite S78racv2.
  (* step 20712: M pop12 (1,) *)
  apply (pop12 1 [6658736; 1408233; 320488; 60056; 6607; 2187; 1109; 321; 226; 48; 5] 9854526 3476824 ((1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78racv3.
Qed.

(* CASCADE78acw: steps 20713-20713 of the CASCADE78 chain. *)
