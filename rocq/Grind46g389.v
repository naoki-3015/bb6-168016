(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78wf. *)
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
               Grind46g388.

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

Lemma CASCADE78wf : forall w,
  hsteps (HB [329524; 42693; 6925; 1308; 211; 123; 35; 20; 0] 599444 1 64620 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [329524; 42693; 6925; 1308; 211; 123; 35; 20; 0] 599445 1 64622 ((1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 599445 with (599444 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 64622 with (64620 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 16212: M pop12 (1,) *)
  apply (pop12 1 [329524; 42693; 6925; 1308; 211; 123; 35; 20; 0] 599444 64620 ((1, 1) :: repeat (1, 2) 1999628 ++ (2543512, 2) :: (1, 1) :: repeat (1, 2) 15867317 ++ (35427717, 2) :: (1, 1) :: repeat (1, 2) 121665943 ++ (228890634, 2) :: (1, 1) :: repeat (1, 2) 813955298 ++ (808834707, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78wg: steps 16213-16213 of the CASCADE78 chain. *)
