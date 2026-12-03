(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aes. *)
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
               Grind46g533.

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

Lemma CASCADE78aes : forall w,
  hsteps (HB [6143; 3785; 491; 259; 93; 50; 14; 5] 45878 1 72587 (repeat (1, 2) 335089 ++ (1255904, 2) :: (1, 1) :: repeat (1, 2) 2896875 ++ (10694557, 2) :: (1, 1) :: repeat (1, 2) 108196546 ++ (295430931, 2) :: (1, 1) :: repeat (1, 2) 701175532 ++ (840830599, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [6143; 3785; 491; 259; 93; 50; 14; 5] 380967 1 742765 ((1255904, 2) :: (1, 1) :: repeat (1, 2) 2896875 ++ (10694557, 2) :: (1, 1) :: repeat (1, 2) 108196546 ++ (295430931, 2) :: (1, 1) :: repeat (1, 2) 701175532 ++ (840830599, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 380967 with (45878 + 335089)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 742765 with (72587 + 2 * 335089)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 21843: M pop12 (335089,) *)
  apply (pop12 335089 [6143; 3785; 491; 259; 93; 50; 14; 5] 45878 72587 ((1255904, 2) :: (1, 1) :: repeat (1, 2) 2896875 ++ (10694557, 2) :: (1, 1) :: repeat (1, 2) 108196546 ++ (295430931, 2) :: (1, 1) :: repeat (1, 2) 701175532 ++ (840830599, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78aet: steps 21844-21850 of the CASCADE78 chain. *)
