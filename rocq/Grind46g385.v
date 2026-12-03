(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78wa. *)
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
               Grind46g384.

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

Lemma CASCADE78wa : forall w,
  hsteps (HB [32723; 16739; 4791; 2517; 1065; 556; 50; 14; 5] 22593 1 3 (repeat (1, 2) 128458 ++ (578463, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [32723; 16739; 4791; 2517; 1065; 556; 50; 14; 5] 151051 1 256919 ((578463, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 151051 with (22593 + 128458)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 256919 with (3 + 2 * 128458)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 16099: M pop12 (128458,) *)
  apply (pop12 128458 [32723; 16739; 4791; 2517; 1065; 556; 50; 14; 5] 22593 3 ((578463, 2) :: (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78wb: steps 16100-16155 of the CASCADE78 chain. *)
