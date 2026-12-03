(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78fs. *)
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
               Grind46g106.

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

Lemma CASCADE78fs : forall w,
  hsteps (HB [170383; 20995; 11789; 4029; 2316; 266; 48; 5] 270660 1 3473 (repeat (1, 2) 616809 ++ (2485796, 2) :: (1, 1) :: repeat (1, 2) 5337374 ++ (8316338, 2) :: (1, 1) :: repeat (1, 2) 47768142 ++ (15422078, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [170383; 20995; 11789; 4029; 2316; 266; 48; 5] 887469 1 1237091 ((2485796, 2) :: (1, 1) :: repeat (1, 2) 5337374 ++ (8316338, 2) :: (1, 1) :: repeat (1, 2) 47768142 ++ (15422078, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 887469 with (270660 + 616809)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1237091 with (3473 + 2 * 616809)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4965: M pop12 (616809,) *)
  apply (pop12 616809 [170383; 20995; 11789; 4029; 2316; 266; 48; 5] 270660 3473 ((2485796, 2) :: (1, 1) :: repeat (1, 2) 5337374 ++ (8316338, 2) :: (1, 1) :: repeat (1, 2) 47768142 ++ (15422078, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ft: steps 4966-4979 of the CASCADE78 chain. *)
