(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78wd. *)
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
               Grind46g386.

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

Lemma CASCADE78wd : forall w,
  hsteps (HB [42693; 6925; 1308; 211; 123; 35; 20; 0] 72604 1 85605 (repeat (1, 2) 256920 ++ (64621, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [42693; 6925; 1308; 211; 123; 35; 20; 0] 329524 1 599445 ((64621, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 329524 with (72604 + 256920)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 599445 with (85605 + 2 * 256920)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 16205: M pop12 (256920,) *)
  apply (pop12 256920 [42693; 6925; 1308; 211; 123; 35; 20; 0] 72604 85605 ((64621, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78we: steps 16206-16211 of the CASCADE78 chain. *)
