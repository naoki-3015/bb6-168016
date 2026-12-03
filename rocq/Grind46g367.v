(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ux. *)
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
               Grind46g366.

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

Lemma CASCADE78ux : forall w,
  hsteps (HB [27136; 4025; 491; 259; 93; 50; 14; 5] 44594 1 3305 (repeat (1, 2) 92451 ++ (228113, 2) :: (1, 1) :: repeat (1, 2) 770219 ++ (2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [27136; 4025; 491; 259; 93; 50; 14; 5] 137045 1 188207 ((228113, 2) :: (1, 1) :: repeat (1, 2) 770219 ++ (2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 137045 with (44594 + 92451)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 188207 with (3305 + 2 * 92451)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 15268: M pop12 (92451,) *)
  apply (pop12 92451 [27136; 4025; 491; 259; 93; 50; 14; 5] 44594 3305 ((228113, 2) :: (1, 1) :: repeat (1, 2) 770219 ++ (2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78uy: steps 15269-15274 of the CASCADE78 chain. *)
