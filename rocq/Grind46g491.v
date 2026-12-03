(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78acl. *)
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
               Grind46g490.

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

Lemma CASCADE78acl : forall w,
  hsteps (HB [60056; 6607; 2187; 1109; 321; 226; 48; 5] 100630 1 5485 (repeat (1, 2) 219858 ++ (30247, 2) :: (1, 1) :: repeat (1, 2) 963031 ++ (449677, 2) :: (1, 1) :: repeat (1, 2) 4702424 ++ (3476825, 2) :: (1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [60056; 6607; 2187; 1109; 321; 226; 48; 5] 320488 1 445201 ((30247, 2) :: (1, 1) :: repeat (1, 2) 963031 ++ (449677, 2) :: (1, 1) :: repeat (1, 2) 4702424 ++ (3476825, 2) :: (1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 320488 with (100630 + 219858)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 445201 with (5485 + 2 * 219858)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 20687: M pop12 (219858,) *)
  apply (pop12 219858 [60056; 6607; 2187; 1109; 321; 226; 48; 5] 100630 5485 ((30247, 2) :: (1, 1) :: repeat (1, 2) 963031 ++ (449677, 2) :: (1, 1) :: repeat (1, 2) 4702424 ++ (3476825, 2) :: (1, 1) :: repeat (1, 2) 38275127 ++ (170975417, 2) :: (1, 1) :: repeat (1, 2) 345127139 ++ (2243181665, 2) :: (1, 1) :: repeat (1, 2) 4728902944 ++ (32267169063, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78acm: steps 20688-20693 of the CASCADE78 chain. *)
