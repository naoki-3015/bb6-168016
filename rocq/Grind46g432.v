(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ys. *)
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
               Grind46g431.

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

Lemma CASCADE78ys : forall w,
  hsteps (HB [53195; 14819; 7437; 1999; 1440; 285; 40; 14; 5] 98040 1 21649 (repeat (1, 2) 369642 ++ (556890, 2) :: (1, 1) :: repeat (1, 2) 3136488 ++ (10116770, 2) :: (1, 1) :: repeat (1, 2) 40885538 ++ (1077653776, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [53195; 14819; 7437; 1999; 1440; 285; 40; 14; 5] 467682 1 760933 ((556890, 2) :: (1, 1) :: repeat (1, 2) 3136488 ++ (10116770, 2) :: (1, 1) :: repeat (1, 2) 40885538 ++ (1077653776, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 467682 with (98040 + 369642)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 760933 with (21649 + 2 * 369642)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 17836: M pop12 (369642,) *)
  apply (pop12 369642 [53195; 14819; 7437; 1999; 1440; 285; 40; 14; 5] 98040 21649 ((556890, 2) :: (1, 1) :: repeat (1, 2) 3136488 ++ (10116770, 2) :: (1, 1) :: repeat (1, 2) 40885538 ++ (1077653776, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78yt: steps 17837-17843 of the CASCADE78 chain. *)
