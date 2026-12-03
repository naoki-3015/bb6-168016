(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aae. *)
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
               Grind46s Grind46g460.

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

Lemma CASCADE78aae : forall w,
  hsteps (HB [19137562; 2347438; 245621; 37979; 19620; 465; 304; 41; 14; 5] 31466152 1 9021407 (repeat (1, 2) 81771080 ++ (914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [19137562; 2347438; 245621; 37979; 19620; 465; 304; 41; 14; 5] 113237232 1 172563567 ((914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78raae1.
  rewrite S78raae2.
  (* step 18561: M pop12 (81771080,) *)
  apply (pop12 81771080 [19137562; 2347438; 245621; 37979; 19620; 465; 304; 41; 14; 5] 31466152 9021407 ((914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78raae3.
Qed.

(* CASCADE78aaf: steps 18562-18580 of the CASCADE78 chain. *)
